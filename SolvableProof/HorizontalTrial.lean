import SolvableProof.Project

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

def radius (b p : ℕ) := b+p+b

structure Trial (C : Config D π) (p b s : ℕ) where
  aux : Batch D.toAmbient (2*Grid.size (C.Λ p))
  sep : aux.Apart (D.U s)
  d : ℕ
  bounded : ∀ ⦃x y⦄, aux.test x y → D.U d x y
  R : Bool → Cell (product D J)
  cost : ℕ
  level : ∀ i ⦃α β⦄, R i α β → D.U cost α.1 β.1 ∧
    ∃ l ∈ C.Λ p, D.J cost (C.value α) l (C.value β)
  pick : X → Bool
  bm : Measurable pick
  near : ∀ ⦃x y u⦄, D.U (radius b p) x y → ¬ aux.dom y → u ∈ C.addr p →
    (R (pick x)).dom (y,u)
  old : ∀ i ⦃α β⦄, (R i).dom α → (R i).dom β →
    (∃ l ∈ C.Λ p, D.J b (C.value α) l (C.value β)) → R i α β
  lift : ∀ i ⦃x g y u⦄, D.J p x g y → (R i).dom (x,u*π g) → (R i).dom (y,u) →
    R i (x,u*π g) (y,u)

theorem trial [IsMulCommutative π.ker] (C : Config D π) (p b s : ℕ) :
    Nonempty (Trial C p b s) := by
  let r := C.h p+p+C.h p + b + (C.h p+s+C.h p)
  let F := (disk D.L r).filter (· ∈ C.Λ p)
  obtain ⟨Z⟩ := panel C p F (disk D.L r) (fun _ h => (Finset.mem_filter.mp h).2)
  obtain ⟨E⟩ := view C p r (radius b p) Z
  have hs : C.h p+s+C.h p ≤ r := by unfold r; omega
  have same (i) (α β : X × J) (h : (E.cell i none).dom α) (h' : (E.cell i none).dom β)
      (l : Γ) (hl : l ∈ C.Λ p) (e : D.J r (C.value α) l (C.value β)) :
      E.cell i none α β :=
    E.same _ _ h.1 h'.1 e (Finset.mem_filter.mpr ⟨e.disk,hl⟩)
  refine ⟨{
    aux := E.aux hs
    sep := E.apart hs
    d := C.h p+E.limit+C.h p
    bounded := fun _ _ h => E.aux_bound hs h
    R := fun i => E.cell i none
    cost := C.h p+E.limit+C.h p
    level := ?_
    pick := E.W.pick
    bm := E.W.bm_pick
    near := fun _ _ _ e h hu => (E.dom _ _).mpr (E.residual hs h (E.W.covers e) hu)
    old := ?_
    lift := ?_
  }⟩
  · intro i α β h
    obtain ⟨l,hl,he⟩ := E.horizontal i h
    exact ⟨E.bound _ _ h,l,hl,he.mono (by omega)⟩
  · rintro i α β h h' ⟨l,hl,e⟩
    exact same _ _ _ h h' l hl (e.mono (by unfold r; omega))
  · intro i x g y u e h h'
    obtain ⟨l,hl,he⟩ := C.across h.1.2.1 h'.1.2.1 e
    exact same _ _ _ h h' l hl (he.mono (by unfold r; omega))

end Parallel
end SolvableHyperfinite
