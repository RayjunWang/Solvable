import SolvableProof.Rare
import Mathlib.Data.Nat.Log

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Home

/-- A uniform multiplicative height bound on one elementary move. -/
structure Speed (H : Home D) (R : Test D.toAmbient) (K : ℕ) (h : X → ℕ) : Prop where
  pos : 1 ≤ K
  low : ∀ x, 1 ≤ h x
  bm : Measurable h
  gain : ∀ s, ∀ ⦃x y⦄, H.step R s x y → h y ≤ K*(s+1)*h x

def stretch (K d : ℕ) := (K*(d+1))^d
def base (K d : ℕ) := stretch K d + 2
def band (K d u : ℕ) := Nat.log (base K d) u
def choice (K d u : ℕ) := base K d ^ (band K d u + 1)
def stripe (K d u : ℕ) := decide (band K d u % 2 = 0)

variable {K d : ℕ} {h : X → ℕ}

theorem base_pos (K d) : 1 < base K d := by unfold base; omega

theorem choice_high (K d u) : u < choice K d u :=
  Nat.lt_pow_succ_log_self (base_pos K d) u

theorem choice_le (K d) {u : ℕ} (h : 1 ≤ u) : choice K d u ≤ base K d*u := by
  rw [choice,pow_succ',band]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

theorem band_next (K d) {u v : ℕ} (h : v ≤ stretch K d * u) :
    band K d v ≤ band K d u + 1 := by
  by_cases hv : v = 0
  · simp [band,hv]
  have hs : base K d * u < base K d * choice K d u :=
    Nat.mul_lt_mul_of_pos_left (choice_high K d u) (by have := base_pos K d; omega)
  by_contra! hl
  have ha := Nat.pow_le_pow_right (n := base K d) (by have := base_pos K d; omega)
    (show (band K d u+1)+1 ≤ band K d v by omega)
  have hb := ha.trans (Nat.pow_log_le_self (base K d) hv)
  rw [pow_succ'] at hb
  have hc : stretch K d * u ≤ base K d * u :=
    Nat.mul_le_mul_right _ (by unfold base; omega)
  exact (not_le_of_gt hs) (hb.trans (h.trans hc))

theorem Speed.along (a : H.Speed R K h) (he : H.travel R d x y) :
    h y ≤ stretch K d*h x := by
  suffices aux : ∀ m x, (H.step R d).path m x y → h y ≤ (K*(d+1))^m * h x from aux _ _ he
  intro m x e
  induction m generalizing x with
  | zero => simp [Test.path_zero e]
  | succ m ih =>
    obtain ⟨z,hz,hk⟩ := e
    rw [pow_succ,mul_assoc]
    exact (ih z hk).trans (Nat.mul_le_mul_left _ (a.gain _ hz))

theorem Speed.band_eq (a : H.Speed R K h) (he : H.travel R d x y)
    (hc : stripe K d (h x) = stripe K d (h y)) : band K d (h x) = band K d (h y) := by
  have hx := band_next K d (a.along he)
  have hy := band_next K d (a.along ((H.travel R d).rev he))
  simp only [stripe,decide_eq_decide] at hc
  omega

theorem Speed.raise (a : H.Speed R K h) {Z : ℕ → X → Prop} (hb : ∀ p, BM (Z p)) :
    H.Speed R (K+2) (fun x => max (h x) (H.height R Z x)) := by
  refine ⟨by omega,fun x => le_trans (a.low x) (le_max_left _ _),
    count_map₂ a.bm (H.bm_height R Z hb) max,?_⟩
  intro s x y e
  let v := max (h x) (H.height R Z x)
  have hv : 1 ≤ v := le_trans (a.low x) (le_max_left _ _)
  have ht : H.height R Z y ≤ v + (s+1) :=
    (height_le (H.edge _ e) Z).trans (Nat.add_le_add_right (le_max_right _ _) _)
  apply max_le
  · exact (a.gain s e).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_max_left _ _))
  · apply ht.trans
    calc
      v+(s+1) ≤ (s+1)*v+(s+1)*v :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_right _ hv)
      _ = 2*(s+1)*v := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem Speed.update (a : H.Speed R K h) (d : ℕ)
    (he : ∀ ⦃x y⦄, S x y → R x y ∨ band K d (h x) = band K d (h y)) :
    H.Speed S (K+base K d) h := by
  refine ⟨by have := a.pos; omega,a.low,a.bm,?_⟩
  intro s x y e
  have hs (f : H.step R s x y) : h y ≤ (K+base K d)*(s+1)*h x :=
    (a.gain _ f).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  rcases e with e|e
  · exact hs (Or.inl e)
  rcases he e with g|g
  · exact hs (Or.inr g)
  have h₀ : choice K d (h x) = choice K d (h y) := by unfold choice; rw [g]
  exact (choice_high K d (h y)).le.trans (h₀.ge.trans ((choice_le K d (a.low x)).trans
    (Nat.mul_le_mul_right _ (le_trans (Nat.le_add_left _ _)
      (Nat.le_mul_of_pos_right _ (by omega))))))

theorem Speed.initial (H : Home D) (R : Test D.toAmbient) :
    H.Speed R 1 (fun _ => 1) :=
  ⟨le_rfl,fun _ => le_rfl,measurable_const,fun _ _ _ _ => by simp⟩

end Home

end Sys
end SolvableHyperfinite
