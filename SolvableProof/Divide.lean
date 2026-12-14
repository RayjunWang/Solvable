import SolvableProof.Home
import SolvableProof.Division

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

/-- A count of divisions may also be used with nonuniform local bounds. -/
theorem divide {k : ℕ → ℕ} (L : Division.Plan D.toAmbient k) (H : Home D)
    (hb : ∀ n, D.Limited (L.B n).rel)
    (ht : ∀ n, H.ball n ≤ L.T n)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ m, ∀ n ≥ m, (L.families n).dom y) :
    D.Small P := by
  apply small_approx L.output
  · intro n x
    obtain ⟨m,hm⟩ := hb (n+1) x
    exact ⟨m,fun _ e => hm _ (L.output_le n e)⟩
  intro x hx y e
  obtain ⟨a,ha⟩ := hc _ hx x (.refl _ _)
  obtain ⟨b,hb⟩ := hc _ hx y e
  obtain ⟨p,hp⟩ := H.cost e
  exact L.eventual ⟨a+b+p,fun n hn =>
    ⟨ha _ (by omega), hb _ (by omega), ht n (H.up (by omega) hp)⟩⟩

namespace Home

variable {k : ℕ → ℕ}

def cap (H : Home D) (F : ∀ n, Batch D.toAmbient (k n)) : ℕ → Test D.toAmbient
  | 0 => (Part.diag _).test
  | n+1 => (( (H.ball n).sum (cap H F n)).power (2*k (n+1)+2)).via (F n).test

def target (H : Home D) (F : ∀ n, Batch D.toAmbient (k n)) (n : ℕ) :=
  ((H.ball n).sum (H.cap F n)).power (4*k (n+1)+4)

theorem cap_control (H : Home D) {F : ∀ n, Batch D.toAmbient (k n)}
    (h : ∀ n, H.Controls (F n).test) (n : ℕ) : H.Controls (H.cap F n) := by
  induction n with
  | zero => exact H.controls_diag
  | succ n ih => exact (((H.controls_ball n).sum ih).power _).via (h n)

theorem divide_control (H : Home D) (F : ∀ n, Batch D.toAmbient (k n))
    (h : ∀ n, H.Controls (F n).test)
    (hs : ∀ n, (F n).Apart (H.target F n).rel)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ m, ∀ n ≥ m, (F n).dom y) :
    D.Small P := by
  let L : Division.Plan D.toAmbient k := {
    B := H.cap F
    T := fun n => (H.ball n).sum (H.cap F n)
    families := F
    old := fun _ => Test.right _ _
    diameter := fun n => by rw [cap]
    apart := hs }
  exact divide L H (fun n => (H.cap_control h n).limited) (fun _ => Test.left _ _) hc

end Home

end Sys
end SolvableHyperfinite
