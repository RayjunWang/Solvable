import SolvableProof.FinalCell

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable {P R : I → Finset Γ} {c : I → ℕ}
  {q N : ℕ} {M : Set (Subgroup Γ)} {x y : X} {g w v : Γ}

namespace Scene

variable (Z : Scene c P R M) (W : Transfer D 0 N Z.F) (b : Bool)

def index {k : ℕ} (he : n = 2*k) : (Bool × Fin k) ≃ Fin (1*n) :=
  Fintype.equivFinOfCardEq (by simp [he])

def layer (Q : Job D I) (i : I) (he : Q.count i = 2*c i) : Layer D (1*Q.count i) where
  F := ⟨fun j => Z.cell W ((index he).symm j).1 i ((index he).symm j).2 Q⟩
  cert x g y := ∃ b j, Z.cell W b i j Q x y ∧ Z.shift W b i j x y = g
  occurs := by
    rintro x g y ⟨b,j,h,_⟩
    refine ⟨index he (b,j),?_⟩
    simpa only [Equiv.symm_apply_apply]
  enough := fun j x y h => ⟨_,_,_,h,rfl⟩
  goes := by
    rintro x g y ⟨b,j,h,rfl⟩
    exact (Z.move W b i j h).goes

include W in
theorem answer (Q : Job D I) (hc : ∀ i, Q.count i = 2*c i)
    (ha : ∀ i, ∀ g ∈ Q.allow i, g ∈ P i)
    (hk : ∀ i, ∀ g ∈ (R i)⁻¹ * R i, g ∈ Q.keep i)
    (hh : ∀ x, Q.dom x → Z.At D N x ∧ D.K x ∈ M) {l : ℕ} (hl : l ≤ N) :
    ∃ Y : Answer Q 1, (∃ m, Y.Budget m) ∧ Y.Covers ∧ Y.Separates (D.Move l) := by
  let Y : Answer Q 1 := {
    layer := fun i => Z.layer W Q i (hc i)
    here := by
      rintro i x ⟨j,h⟩
      exact h.1.1
    area := by
      rintro i x g y ⟨b,j,h,_⟩
      exact h.2.2.1
    keep := by
      rintro i x g y ⟨b,j,h,rfl⟩
      exact hk _ _ (Z.shift_mem W b i j h)
  }
  refine ⟨Y,⟨Z.bound W,?_⟩,?_,?_⟩
  · rintro x g y ⟨i,b,j,h,rfl⟩
    exact Z.move W b i j h
  · apply Small.none
    rintro x ⟨hx,hn⟩
    apply hn
    obtain ⟨i,j,hj⟩ := Z.a.cover (Z.name W (W.pick x) x)
    refine ⟨i,index (hc i) (W.pick x,j),?_⟩
    have h := (Z.dom W (W.pick x) i j Q (x := x)).mpr ⟨hx,W.covers (U.refl D 0 x),hj⟩
    simp only [Y,layer,Equiv.symm_apply_apply]
    exact h
  · intro i r x g y hx hy hg hm he
    let a := (index (hc i)).symm r
    change (Z.cell W a.1 i a.2 Q).dom x at hx
    change (Z.cell W a.1 i a.2 Q).dom y at hy
    obtain ⟨ht,hk'⟩ := hh x hx.1.1
    exact ⟨hx.1,hy.1,he,Z.separates W a.1 i a.2 hx.1.2.1 ht hk' (hg.mono hl)
      (ha _ _ hm) hx.1.2.2 hy.1.2.2⟩

end Scene

end SolvableHyperfinite.Charts
