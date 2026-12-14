import SolvableProof.States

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

def bounded (D : Sys Γ X) (F : Batch D.toAmbient k) (b : ℕ) :=
  ∀ ⦃x y⦄, F.test x y → D.U b x y

/-- Enlarge at the requested scale before applying division. -/
theorem enlarge (F : Batch D.toAmbient k) (b r s : ℕ)
    (hb : bounded D F b) (hF : F.Apart (D.U (r+s+r))) :
    ∃ Y : Batch D.toAmbient k, bounded D Y (r+b+r) ∧ Y.Apart (D.U s) ∧
      ∀ ⦃x y⦄, D.U r x y → F.dom y → Y.dom x := by
  let R := (Home.trivial D).ball r
  have he (i) : ∀ ⦃x y z⦄, (F.atI i).dom x → (F.atI i).dom y →
      R x z → R z y → F.atI i x y := by
    intro x y z hx hy a c
    exact hF i hx hy ((a.1.join c.1).mono (by omega))
  refine ⟨F.expand R he,?_,?_,?_⟩
  · intro x y e
    obtain ⟨u,v,hx,h,hy⟩ := F.expand_le (h := he) e
    exact (hx.1.join (hb h)).join hy.1

  · intro i x y hx hy h
    obtain ⟨u,hu,hux⟩ := ((F.atI i).expand_dom (h := he i)).mp hx
    obtain ⟨v,hv,hvy⟩ := ((F.atI i).expand_dom (h := he i)).mp hy
    exact ⟨u,v,hu,hF i hux hvy ((hu.1.rev.join h).join hv.1),R.rev hv⟩
  · intro x y h hy
    exact (F.expand_dom (h := he)).mpr ⟨y,⟨h,h.ambient⟩,hy⟩

structure Signal (C : Config D π) where
  hit : Bool → X × J → Prop
  bm : ∀ i, BM (hit i)

def Signal.Full (E : Signal C) (p : ℕ) (i : Bool) (x : X) :=
  ∀ u ∈ C.addr p, E.hit i (x,u)

def count (C : Config D π) (p : ℕ) := 2 * Grid.size (C.Λ p)

structure Shift (B : State C p) (B' : State C (p+1)) (E : Signal C) : Prop where
  nest : ∀ i, (B.W i).nest (B'.W i)
  keep : ∀ i ⦃α β⦄, B.W i α β → E.hit i α → E.hit i β
  lift : ∀ i ⦃x g y u w⦄, E.hit i (x,w) → D.J (p+1) x g y →
    u ∈ C.addr (p+1) → u*π g ∈ C.addr (p+1) → B'.W i (x,u*π g) (y,u)

theorem advance [IsMulCommutative π.ker] (B : State C p) (s : ℕ) :
    ∃ (B' : State C (p+1)) (E : Signal C), Shift B B' E ∧
      ∃ (Y : Batch D.toAmbient (count C (p+1))) (b : ℕ),
        bounded D Y b ∧ Y.Apart (D.U s) ∧
        ∀ ⦃x y⦄, (∀ i, ¬E.Full (p+1) i x) → D.U (p+1) x y → Y.dom y := by
  let r := p+1+radius B.b (p+1)
  obtain ⟨T⟩ := trial C (p+1) B.b (r+s+r)
  let E : Signal C := ⟨B.onAt T,B.bm_on T⟩
  have h : Shift B (B.step T) E := ⟨B.extends_old T,
    fun _ _ _ e => B.const_on T e,fun _ _ _ _ _ _ => B.links T⟩
  obtain ⟨Y,hY,hA,hD⟩ := enlarge T.aux T.d r s T.bounded T.sep
  refine ⟨_,E,h,Y,_,hY,hA,?_⟩
  intro x y hx e
  by_contra hn
  apply hx (T.pick x)
  intro u hu
  apply B.good_on T _ hu
  exact fun z hz h => hn (hD (e.rev.join hz) h)

end Parallel
end SolvableHyperfinite
