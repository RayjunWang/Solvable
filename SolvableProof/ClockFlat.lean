import SolvableProof.ClockAccess
import SolvableProof.ClockMark

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

def Past (g : ℕ → Prop) (n : ℕ) := ∀ i < n, g i

theorem past_congr {g t : ℕ → Prop} (h : ∀ n, Past g n → (g n ↔ t n)) (n : ℕ) :
    Past g n ↔ Past t n := by
  induction n with
  | zero => simp [Past]
  | succ n ih =>
    have he (a : ℕ → Prop) : Past a (n+1) ↔ Past a n ∧ a n := by
      simp only [Past,Nat.forall_lt_succ_right]
    rw [he,he,← ih]
    exact and_congr_right (h n)

theorem mark_congr {g t : ℕ → Prop} (h : ∀ n, Past g n → (g n ↔ t n)) :
    mark g = mark t := by
  have he : (∀ n, g n) ↔ (∀ n, t n) :=
    ⟨fun hg n => (h n fun _ _ => hg _).mp (hg _),fun ht n =>
      (h n ((past_congr h n).mpr fun _ _ => ht _)).mpr (ht _)⟩
  have hl : first (fun n => ¬g n) = first (fun n => ¬t n) := by
    by_cases hg : ∀ n, g n
    · have ht := he.mp hg
      simp [first,hg,ht]
    · have ht := mt he.mpr hg
      push Not at ht hg
      have hp (p : ℕ → Prop) : Past p (first fun n => ¬p n) :=
        fun _ hi => not_not.mp (first_min (p := fun n => ¬p n) hi)
      exact le_antisymm
        (first_le (p := fun n => ¬g n) (mt (h _ ((past_congr h _).mpr (hp t))).mp
          (first_spec ht)))
        (first_le (p := fun n => ¬t n) (mt (h _ (hp g)).mpr (first_spec hg)))
  simp only [mark,hl,he]

def pos (e : ℤ) (n : ℕ) := (n:ℤ)*e
theorem pos_next (e : ℤ) (n : ℕ) : pos e (n+1) = pos e n + e := by simp [pos,add_mul]
theorem pos_bound {e : ℤ} (he : e = 1 ∨ e = -1) (n : ℕ) : |pos e n| = (n:ℤ) := by
  rcases he with rfl|rfl <;> simp [pos]

/-- The equal-count run keeps the initial history fixed. -/
def hitPair (F : Field) (j : ℤ) (h t : ℕ) :=
  min (after F j h (t-1)) (after F (j+1) h (t-1))

def single (F : Field) (j : ℤ) (h t : ℕ) :=
  t < hitPair F j h t ∧ after F j h (t-1) ≠ after F (j+1) h (t-1)

def flatTime (F : Field) (e : ℤ) : ℕ → ℕ
  | 0 => tick F 0 (prior F 0 0)
  | n+1 => hitPair F (pos e (n+1)) (prior F 0 0) (flatTime F e n)

def flat (F : Field) (e : ℤ) (n : ℕ) :=
  single F (pos e (n+1)) (prior F 0 0) (flatTime F e n)

variable {F H : Field} {e j : ℤ} {h t v n : ℕ}

theorem Fair.tick_gt (hf : Fair F) (j h) : h < tick F j h :=
  lt_min (hf.hit _ _ _).1 (hf.hit _ _ _).1

theorem flat_long (hf : Fair F) (hp : Past (flat F e) n) : n < flatTime F e n := by
  induction n with
  | zero => exact lt_of_le_of_lt (Nat.zero_le _) (hf.tick_gt _ _)
  | succ n ih =>
    have hs : flatTime F e n < flatTime F e (n+1) := (hp n (by omega)).1
    exact lt_of_le_of_lt (ih fun i hi => hp i (by omega)) hs

theorem flat_finite (hf : Fair F) (he : e = 1 ∨ e = -1) :
    ¬∀ n, flat F e n := by
  intro ha
  obtain ⟨T,hT,hall⟩ := hf (prior F 0 0) (flatTime F e 0)
  have bound (n : ℕ) (hn : n ≤ T) : flatTime F e n < T := by
    induction n with
    | zero => exact hT
    | succ n ih =>
      have hb := ih (by omega)
      have hr := abs_le.mp (le_of_eq (pos_bound he (n+1)))
      have h₁ := after_le (b := flatTime F e n-1) (by omega)
        (hall (pos e (n+1)) (by rw [abs_le]; omega))
      have h₂ := after_le (b := flatTime F e n-1) (by omega)
        (hall (pos e (n+1)+1) (by rw [abs_le]; omega))
      have hne := (ha n).2
      change hitPair F (pos e (n+1)) (prior F 0 0) (flatTime F e n) < T
      unfold hitPair
      omega
  exact (lt_asymm (bound T le_rfl) (flat_long hf (fun _ _ => ha _)))

theorem Access.hit_pair (A : Access F H) (hf : Fair F) (hv : A.seen h v)
    (hr : |j|+1 ≤ 10*((v:ℤ)+1)) (ht : v < t) :
    hitPair F j h t = hitPair H j h t ∧
    (single F j h t ↔ single H j h t) ∧ A.seen h (hitPair F j h t) := by
  have hb : v ≤ t-1 := by omega
  have ha : |j| ≤ 10*((v:ℤ)+1) := by omega
  have hb' : |j+1| ≤ 10*((v:ℤ)+1) := by
    have := abs_le.mp (show |j| ≤ 10*((v:ℤ)+1)-1 by omega)
    rw [abs_le]; omega
  have hl := A.future hv ha hb
  have hu := A.future hv hb' hb
  refine ⟨by unfold hitPair; rw [hl,hu], by unfold single hitPair; rw [hl,hu],?_⟩
  unfold hitPair
  rcases min_choice (after F j h (t-1)) (after F (j+1) h (t-1)) with eq|eq
  · rw [eq]
    exact (A.grow hv ha (lt_of_le_of_lt hb (hf.hit _ _ _).1) (hf.hit _ _ _).2).2
  · rw [eq]
    exact (A.grow hv hb' (lt_of_le_of_lt hb (hf.hit _ _ _).1) (hf.hit _ _ _).2).2

theorem Access.flat_eq (A : Access F H) (hf : Fair F) (he : e = 1 ∨ e = -1) :
    mark (flat F e) = mark (flat H e) := by
  have hc := A.compare hf A.start (j := 0) (by decide)
  have state (n : ℕ) (hp : Past (flat F e) n) :
      flatTime F e n = flatTime H e n ∧ A.seen (prior F 0 0) (flatTime F e n) ∧
      ∃ v, A.seen (prior F 0 0) v ∧ n ≤ v ∧ v < flatTime F e n := by
    induction n with
    | zero =>
      have ht := (A.hit_pair hf hc.seen (j := 0) (by simp; omega)
        (Nat.lt_succ_self _)).2.2
      simp only [hitPair,Nat.add_sub_cancel] at ht
      exact ⟨hc.whenEq,ht,_,hc.seen,Nat.zero_le _,hf.tick_gt _ _⟩
    | succ n ih =>
      obtain ⟨ht,hc',v,hv,hn,hu⟩ := ih fun i hi => hp _ (by omega)
      have hh := A.hit_pair hf hv (j := pos e (n+1)) (by rw [pos_bound he]; omega) hu
      refine ⟨?_,hh.2.2,_,hc',?_,?_⟩
      · simp only [flatTime,← hc.last, ← ht]
        exact hh.1
      · omega
      · exact (hp n (by omega)).1
  apply mark_congr
  intro n hp
  obtain ⟨ht,hc',v,hv,hn,hu⟩ := state n hp
  unfold flat
  rw [← hc.last,← ht]
  exact (A.hit_pair hf hv (j := pos e (n+1)) (by rw [pos_bound he]; omega) hu).2.1

end SolvableHyperfinite.Clock
