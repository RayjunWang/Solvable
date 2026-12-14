import SolvableProof.Descent
import SolvableProof.Transfer

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

/-- The final observation contains a coordinate for every color test.
The list of sites includes both ends of all comparisons. -/
structure Scene (c : I → ℕ) (P R : I → Finset Γ) (M : Set (Subgroup Γ)) where
  B : Finset Γ
  one : 1 ∈ B
  symm : ∀ s ∈ B, s⁻¹ ∈ B
  ratios : ∀ i, ∀ v ∈ R i, ∀ w ∈ R i, ∀ k ∈ P i, w*k*v⁻¹ ∈ B
  q : ℕ
  enough : B.card+1 ≤ q
  code : (B → Clock.Color) ↪ Fin q
  a : Board c P R M B q
  U : Finset Γ
  H : Finset Γ
  C : Finset Γ
  F : Finset Γ
  mem : ∀ i, R i ⊆ U
  query : ∀ i j (z y : Name Γ q), (∀ v ∈ U, z v = y v) →
    (a.a i j).useAt z = (a.a i j).useAt y ∧ (a.a i j).rep z = (a.a i j).rep y
  sub : U ⊆ H
  moves : ∀ i, ∀ v ∈ U, ∀ k ∈ P i, v*k ∈ H
  sub' : H ⊆ C
  near : B*H ⊆ C
  shifts : ∀ i, P i ⊆ F
  centers : C ⊆ F
  colors : B ⊆ F
  words : ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ F

theorem scene [Finite I] (Z : Chart c P R M) : Nonempty (Scene c P R M) := by
  letI := Fintype.ofFinite I
  let L := Finset.univ.biUnion R
  let V := Finset.univ.biUnion P
  have hL (i) : R i ⊆ L := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have hV (i) : P i ⊆ V := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  let W := Z.T ∪ L*V*L⁻¹
  let B := symmList W
  have hB : Z.T ⊆ B := fun _ h => in_symmList (Finset.mem_union_left _ h)
  letI : Fintype (B → Clock.Color) := Fintype.ofFinite _
  let q := B.card+1+Fintype.card (B → Clock.Color)
  let code : (B → Clock.Color) ↪ Fin q :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (Nat.le_add_left _ _))
  have hq : B.card+1 ≤ q := Nat.le_add_right _ _
  let b := Z.board q ((Nat.add_le_add_right (Finset.card_le_card hB) _).trans hq)
  let a : Board c P R M B q :=
    ⟨b.a,b.cover,b.mem,fun i j K h z hz =>
      b.ok i j K h z ⟨hz.coset,fun _ hs => hz.detect (hB hs)⟩⟩
  let f (z : Name Γ q) (u : Σ i, Fin (c i)) :=
    ((a.a u.1 u.2).useAt z,(a.a u.1 u.2).rep z)
  obtain ⟨Y,hY⟩ := reads_pi (u := f) (fun u =>
    (a.a u.1 u.2).sr.pair (a.a u.1 u.2).rr)
  let U := L ∪ Y
  let H := U ∪ U*V
  let C := H ∪ B*H
  let F := (V ∪ C) ∪ (B ∪ C⁻¹*C)
  refine ⟨B,by simp [B,symmList],inv_symmList W,?_,q,hq,code,a,U,H,C,F,?_,?_,
    Finset.subset_union_left,?_,Finset.subset_union_left,Finset.subset_union_right,?_,?_,?_,?_⟩
  · intro i v hv w hw k hk
    exact in_symmList (Finset.mem_union_right _ (Finset.mul_mem_mul
      (Finset.mul_mem_mul (hL i hw) (hV i hk)) (Finset.inv_mem_inv (hL i hv))))
  · exact fun i => (hL i).trans Finset.subset_union_left
  · intro i j z y h
    have e := hY z y (fun g hg => by simpa only [Name.shift] using h g (Finset.mem_union_right _ hg))
    exact Prod.mk.inj (congrFun e ⟨i,j⟩)
  · exact fun i _ h _ k => Finset.mem_union_right _ (Finset.mul_mem_mul h (hV i k))
  · exact fun i => (hV i).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact Finset.subset_union_left.trans Finset.subset_union_right
  · exact fun _ h _ k => Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mul_mem_mul (Finset.inv_mem_inv h) k))

end SolvableHyperfinite.Charts
