import SolvableProof.Visits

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

def step (H : Home D) (R : Test D.toAmbient) (s : ℕ) := (H.ball s).sum R
def travel (H : Home D) (R : Test D.toAmbient) (s : ℕ) := (H.step R s).power s

theorem grow (H : Home D) (R : Test D.toAmbient) (h : n ≤ m) : H.step R n ≤ H.step R m :=
  Test.sum_le (le_trans (H.up h) (Test.left _ _)) (Test.right _ _)

theorem farther (H : Home D) (R : Test D.toAmbient) (h : n ≤ m) : H.travel R n ≤ H.travel R m :=
  Test.power_le (H.grow R h) h

theorem triangle (H : Home D) {R : Test D.toAmbient}
    (h : H.travel R p x y) (k : H.travel R q y z) : H.travel R (p+q) x z :=
  Test.path_add (Test.path_map (R := H.step R p) h (H.grow R (by omega)))
    (Test.path_map (R := H.step R q) k (H.grow R (by omega)))

theorem reach (H : Home D) (R : Test D.toAmbient) (h : D.E x y) :
    ∃ n, H.travel R n x y := by
  obtain ⟨n,hn⟩ := H.cost h
  exact ⟨n+1, (H.step R (n+1)).le_power (by omega)
    (Or.inl (H.up (Nat.le_succ _) hn))⟩

theorem edge (H : Home D) (R : Test D.toAmbient) (h : H.step R p x y) :
    H.travel R (p+1) x y :=
  (H.step R (p+1)).le_power (by omega) (H.grow R (Nat.le_succ _) h)

variable (H R) (Z : ℕ → X → Prop)

def Ceiling (x : X) (a : ℕ) : Prop :=
  ∀ p s : ℕ, ∀ u : X, H.travel R s x u → Z p u → p < a+s

def high (x : X) := ¬∃ a, H.Ceiling R Z x a
def height (x : X) := first (H.Ceiling R Z x)

theorem bm_ceiling (hZ : ∀ p, BM (Z p)) (a : ℕ) : BM (fun x => H.Ceiling R Z x a) := by
  apply BM.all
  intro p
  apply BM.all
  intro s
  apply D.toAmbient.forall_of (f := id) measurable_id
  · exact fun _ _ h => (H.travel R s).ambient h
  · exact fun _ h => (H.travel R s).br.pull measurable_id h
  · exact fun _ h => ((hZ p).pull h).imp (BM.const _)

theorem bm_height (hZ : ∀ p, BM (Z p)) : Measurable (H.height R Z) :=
  first_meas (r := H.Ceiling R Z) (H.bm_ceiling R Z hZ)

variable {H R Z}

theorem Ceiling.move (h : H.Ceiling R Z x n) (e : H.travel R p x y) :
    H.Ceiling R Z y (n+p) := by
  intro q s u hu hz
  have hh := h q (p+s) u (H.triangle e hu) hz
  omega

theorem height_le (e : H.travel R p x y) (Z : ℕ → X → Prop) :
    H.height R Z y ≤ H.height R Z x + p := by
  by_cases he : ∃ a, H.Ceiling R Z x a
  · exact first_le (p := H.Ceiling R Z y) ((first_spec he).move e)
  · have hn : ¬∃ a, H.Ceiling R Z y a := fun ⟨_,h⟩ =>
      he ⟨_,h.move ((H.travel _ _).rev e)⟩
    rw [height, first,dif_neg hn]
    omega

theorem height_avoids (h : ¬H.high R Z x) (e : Z p x) : p < H.height R Z x := by
  have hc : H.Ceiling R Z x (H.height R Z x) := first_spec (not_not.mp h)
  exact hc p 0 x ((H.travel R 0).self _) e

theorem high.visits (h : H.high R Z x) (m : ℕ) :
    ∃ p ≥ m, ∃ u, Z p u ∧ H.travel R p x u := by
  have hn : ¬H.Ceiling R Z x m := fun hh => h ⟨m,hh⟩
  unfold Ceiling at hn
  push Not at hn
  obtain ⟨p,s,u,hu,hz,hp⟩ := hn
  exact ⟨p,by omega,u,hz,H.farther R (by omega) hu⟩

end Home

end Sys
end SolvableHyperfinite
