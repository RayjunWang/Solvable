import SolvableProof.Words

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

/-- The hit test at a position, with a specified last update date. -/
abbrev Field := ℤ → ℕ → ℕ → Prop

def Shift (F H : Field) (e : ℤ) : Prop := ∀ (r : ℤ), H r = F (r+e)
def Fair (F : Field) : Prop :=
  ∀ h b : ℕ, ∃ t > b, ∀ r : ℤ, |r| ≤ (t:ℤ)+5 → F r h t
def BField (F : X → Field) := ∀ r h t, BM (fun x => F x r h t)

/-- Dates at which lower bounds on the accessible radius have been witnessed.
If the history is empty the witness is itself a permitted initial date. -/
structure Access (F H : Field) where
  seen : ℕ → ℕ → Prop
  start : seen 0 0
  test : ∀ {h v r t}, seen h v → |r| ≤ 10*((v:ℤ)+1) → v < t → (F r h t ↔ H r h t)
  grow : ∀ {h v r t}, seen h v → |r| ≤ 10*((v:ℤ)+1) → v < t → F r h t →
    seen t t ∧ seen h t

def after (F : Field) (r : ℤ) (h b : ℕ) :=
  first fun t => b < t ∧ F r h t

def date (F : Field) (r : ℤ) (h : ℕ) : ℕ → ℕ
  | 0 => h
  | k+1 => after F r (date F r h k) (date F r h k)

def Vertex (F : Field) (j : ℤ) (h : ℕ) :=
  ∃ k, date F j h (k+1) ≠ date F (j+1) h (k+1)

def shared (F : Field) (j : ℤ) (h : ℕ) :=
  first fun k => date F j h (k+1) ≠ date F (j+1) h (k+1)

def prior (F : Field) (j : ℤ) (h : ℕ) :=
  date F j h (shared F j h)

def tick (F : Field) (j : ℤ) (h : ℕ) :=
  min (after F j h h) (after F (j+1) h h)

def orient (F : Field) (j : ℤ) (h : ℕ) : Bool :=
  decide (after F j h h < after F (j+1) h h)

variable {F H : Field} {e r j : ℤ} {h k b t n : ℕ}

theorem Fair.exists_after (hf : Fair F) (r : ℤ) (h b : ℕ) :
    ∃ t, b < t ∧ F r h t := by
  obtain ⟨t,ht,hb⟩ := hf h (b+r.natAbs)
  exact ⟨t,by omega,hb r (by rw [abs_le]; omega)⟩

theorem Fair.hit (hf : Fair F) (r : ℤ) (h b : ℕ) :
    b < after F r h b ∧ F r h (after F r h b) :=
  first_spec (hf.exists_after r h b)

theorem after_le (ht : b < t) (hx : F r h t) : after F r h b ≤ t :=
  first_le (p := fun s => b < s ∧ F r h s) ⟨ht,hx⟩

theorem after_existing (hf : Fair F) (hl : h ≤ b) (hu : b < after F r h h) :
    after F r h b = after F r h h := by
  have hb := hf.hit r h b
  exact le_antisymm (after_le hu (hf.hit r h h).2) (after_le (by omega) hb.2)

theorem Fair.incr (hf : Fair F) (r : ℤ) (h : ℕ) : StrictMono (date F r h) :=
  strictMono_nat_of_lt_succ fun k => (hf.hit _ _ _).1

theorem Fair.lower (hf : Fair F) (r : ℤ) (h k : ℕ) : h+k ≤ date F r h k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf.incr r h (Nat.lt_succ_self k)))

theorem date_add (F : Field) (r : ℤ) (h i k : ℕ) :
    date F r h (i+k) = date F r (date F r h i) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, date, ih]; rfl

theorem shared_eq (hk : k ≤ shared F j h) : date F j h k = date F (j+1) h k := by
  cases k with
  | zero => rfl
  | succ k => exact not_ne_iff.mp (first_min
      (p := fun n => date F j h (n+1) ≠ date F (j+1) h (n+1)) hk)

theorem Vertex.diff (hv : Vertex F j h) :
    after F j (prior F j h) (prior F j h) ≠ after F (j+1) (prior F j h) (prior F j h) := by
  have he : date F j h (shared F j h+1) ≠ date F (j+1) h (shared F j h+1) := first_spec hv
  simp only [date, ← shared_eq (F := F) (j := j) (h := h) le_rfl] at he
  exact he

theorem Vertex.suffix (hv : Vertex F j h) (hk : k ≤ shared F j h) :
    Vertex F j (date F j h k) ∧
    shared F j (date F j h k) = shared F j h-k ∧
    prior F j (date F j h k) = prior F j h := by
  let m := shared F j h-k
  have he (n : ℕ) :
      date F j (date F j h k) n ≠ date F (j+1) (date F j h k) n ↔
      date F j h (k+n) ≠ date F (j+1) h (k+n) := by
    rw [date_add, date_add F (j+1),shared_eq hk]
  have hd := (he (m+1)).mpr (by
    rw [show k+(m+1) = shared F j h+1 by unfold m; omega]
    exact first_spec hv)
  have hm : shared F j (date F j h k) = m := by
    refine le_antisymm (first_le
      (p := fun n => date F j (date F j h k) (n+1) ≠ date F (j+1) (date F j h k) (n+1)) hd) ?_
    by_contra! hl
    have hz : date F j (date F j h k) (shared F j (date F j h k)+1) ≠
        date F (j+1) (date F j h k) (shared F j (date F j h k)+1) :=
      first_spec (p := fun n => date F j (date F j h k) (n+1) ≠
        date F (j+1) (date F j h k) (n+1)) ⟨m,hd⟩
    exact (he _).mp hz (shared_eq (by unfold m at hl; omega))
  refine ⟨⟨m,hd⟩,hm,?_⟩
  unfold prior
  rw [hm,← date_add,show k+m = shared F j h by unfold m; omega]

theorem Shift.swap (hs : Shift F H e) : Shift H F (-e) := by
  intro r
  rw [hs,show r+-e+e = r by omega]

theorem Shift.after (hs : Shift F H e) (r h b) :
    Clock.after H r h b = Clock.after F (r+e) h b := by unfold Clock.after; rw [hs r]

theorem Shift.date (hs : Shift F H e) (r h k) :
    Clock.date H r h k = Clock.date F (r+e) h k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Clock.date,ih,hs.after]

theorem Shift.shared_date (hs : Shift F H e) (he : e = 1 ∨ e = -1)
    (hk : shared F 0 0 ≤ shared H 0 0) :
    ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ (r+e = 0 ∨ r+e = 1) ∧
      ∀ n, n ≤ shared F 0 0 → Clock.date F 0 0 n = Clock.date H 0 0 n := by
  rcases he with rfl|rfl
  · refine ⟨0,Or.inl rfl,Or.inr rfl,fun n hn => ?_⟩
    rw [hs.date,shared_eq hn]
  · refine ⟨1,Or.inr rfl,Or.inl rfl,fun n hn => ?_⟩
    rw [shared_eq (hn.trans hk),hs.date]
    norm_num

end SolvableHyperfinite.Clock
