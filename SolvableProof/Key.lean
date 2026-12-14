import SolvableProof.Sizes
import SolvableProof.LogBorel
import SolvableProof.ClockData

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log


/-- Parameters of one of the two readings. -/
structure Key where
  N : ℕ
  l : ℕ
  R : ℕ
  n : ℕ
  i : Bool
  pos : 1 ≤ N
  len : 1 ≤ l
  late : l ≤ n

def parity (l t : ℕ) : Bool := decide (t/l % 2 = 0)
def Key.Permit (K : Key) (t : ℕ) : Prop :=
  K.n ≤ t ∧ K.l ∣ t ∧ parity K.l t = K.i

variable {K : Key}
variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}


theorem spacing {a b l : ℕ} (h : a < b) (ha : l ∣ a) (hb : l ∣ b) : a+l ≤ b := by
  have := Nat.le_of_dvd (show 0 < b-a by omega) (Nat.dvd_sub hb ha)
  omega

theorem Key.soon (K : Key) (b : ℕ) (hb : K.n ≤ b) :
    ∃ t, b+K.l ≤ t ∧ t ≤ b+3*K.l ∧ K.Permit t := by
  have hq : ∃ q, b/K.l+2 ≤ q ∧ q ≤ b/K.l+3 ∧ decide (q % 2 = 0) = K.i := by
    by_cases he : decide ((b/K.l+2) % 2 = 0) = K.i
    · exact ⟨_,le_rfl,by omega,he⟩
    · refine ⟨b/K.l+3,by omega,le_rfl,?_⟩
      cases h : K.i <;> simp [h] at he ⊢ <;> omega
  obtain ⟨q,hl,hu,he⟩ := hq
  have hs := Nat.mod_add_div b K.l
  have hm := Nat.mod_lt b (show 0 < K.l from K.len)
  have ha := Nat.mul_le_mul_left K.l hl
  have hc := Nat.mul_le_mul_left K.l hu
  rw [Nat.mul_add] at ha hc
  refine ⟨K.l*q,by omega,by omega,by omega,dvd_mul_right _ _,?_⟩
  rw [parity, Nat.mul_div_cancel_left _ (show 0 < K.l from K.len)]
  exact he

variable (D K)

def Initial (x : X) (t : ℕ) := K.Permit t ∧ D.Block x t K.l K.R

def Ask (x : X) (h t : ℕ) :=
  if h = 0 then D.Initial K x t else D.Hit (8*K.N) x h t

def field (s : G) (x : X) : Clock.Field := fun r => D.Ask K ((s^r) • x)
def dates (x : X) := Clock.date (D.field K 1 x) 0 0

variable {D K}

theorem Initial.raw (ha : D.Initial K x t) : D.onAt x t := (ha.2.last K.len).center

theorem Initial.ask (ha : D.Initial K x t) (h : ℕ) : D.Ask K x h t := by
  unfold Ask
  split
  · exact ha
  · exact ha.raw.hit _ _

theorem Ask.hit (ha : D.Ask K x h t) : D.Hit (8*K.N) x h t := by
  unfold Ask at ha
  split at ha
  · exact ha.raw.hit _ _
  · exact ha

theorem bm_init [Countable G] (D : Log G X) (K : Key) (t) :
    BM (fun x => D.Initial K x t) :=
  (BM.const _).conj (D.bm_block _ _ _)

theorem bm_field [Countable G] (D : Log G X) (K : Key) (s : G) :
    Clock.BField (D.field K s) := by
  intro r h t
  by_cases he : h = 0
  · simpa only [field,Ask,if_pos he] using (D.bm_init K t).pull (measurable_const_smul (s^r))
  · simpa only [field,Ask,if_neg he] using
      (D.bm_hit (8*K.N) h t).pull (measurable_const_smul (s^r))

theorem field_shift (D : Log G X) (K : Key) (s : G) (x : X) :
    Clock.Shift (D.field K s x) (D.field K s (s • x)) 1 := by
  intro r
  simp only [field,zpow_add,zpow_one,smul_smul]

theorem field_root (D : Log G X) (K : Key) (x : X) (s : G) :
    D.field K s x 0 = D.Ask K x := by simp [field]

theorem field_date (D : Log G X) (K : Key) (x : X) (s : G) (k : ℕ) :
    Clock.date (D.field K s x) 0 0 k = D.dates K x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold dates at *
    simp only [Clock.date,Clock.after,field_root,ih]

theorem Recurs.fair (hr : D.Recurs x) (K : Key) (s : G) : Clock.Fair (D.field K s x) := by
  intro h a
  let C := K.R + (3*K.l+6)*D.L.len s
  obtain ⟨b,hb,hb'⟩ := hr C (3*K.l) (K.n+a+1)
  obtain ⟨t,hl,hu,hp⟩ := K.soon b (by omega)
  refine ⟨t,by omega,?_⟩
  intro r hbound
  apply Initial.ask
  refine ⟨hp,?_⟩
  intro w hw ht
  have hw' : b < w := by omega
  have hr' : r.natAbs ≤ (3*K.l+6)*w^2 := by
    rw [abs_le] at hbound
    have h₁ : w ≤ w^2 := Nat.le_self_pow (by decide) _
    have h₂ := Nat.le_mul_of_pos_right (3*K.l+5) (show 0 < w^2 by omega)
    rw [show 3*K.l+6 = 3*K.l+5+1 by omega,add_mul,one_mul]
    omega
  apply (hb' w hw' (by omega)).translate
  calc
    _ ≤ K.R + ((3*K.l+6)*w^2)*D.L.len s :=
      Nat.add_le_add_left ((length_zpow _ _ _).trans (Nat.mul_le_mul_right _ hr')) _
    _ ≤ K.R*w^2 + ((3*K.l+6)*w^2)*D.L.len s := Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) _
    _ = C*w^2 := by unfold C; ring

end Log
end SolvableHyperfinite
