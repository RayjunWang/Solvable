import SolvableProof.Detection

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

/-- One member of a finite family of clopen charts. -/
structure Piece (J : Type u) [Group J] (q : ℕ) where
  useAt : Name J q → Prop
  rep : Name J q → J
  sr : Reads J Name.see useAt
  rr : Reads J Name.see rep

variable {P R : I → Finset J} {T : Finset J} {c : I → ℕ} {M : Set (Subgroup J)}

def Piece.On (a : Piece J q) (V : Finset J) (z : Name J q) (k : J) :=
  a.useAt z → a.useAt (k • z) → k ∈ V → z (a.rep z) = z (a.rep (k • z) * k)

structure Board (c : I → ℕ) (P R : I → Finset J) (M : Set (Subgroup J))
    (T : Finset J) (q : ℕ) where
  a : ∀ i, Fin (c i) → Piece J q
  cover : ∀ z, ∃ i j, (a i j).useAt z
  mem : ∀ i j z, (a i j).useAt z → (a i j).rep z ∈ R i
  ok : ∀ i j K, K ∈ M → ∀ z, Valid K T z → ∀ k, (a i j).On (P i) z k

structure Chart (c : I → ℕ) (P R : I → Finset J) (M : Set (Subgroup J)) where
  T : Finset J
  one : 1 ∈ T
  symm : ∀ s ∈ T, s⁻¹ ∈ T
  board : ∀ q, T.card+1 ≤ q → Board c P R M T q

/-- A finite common window for all families and representatives. -/
structure Focus (c : I → ℕ) (P R : I → Finset J) (M : Set (Subgroup J)) where
  B : Finset J
  one : 1 ∈ B
  symm : ∀ s ∈ B, s⁻¹ ∈ B
  ratios : ∀ i, ∀ v ∈ R i, ∀ w ∈ R i, ∀ k ∈ P i, w*k*v⁻¹ ∈ B
  a : Board c P R M B (B.card+1)
  U : Finset J
  H : Finset J
  C : Finset J
  mem : ∀ i, R i ⊆ U
  query : ∀ i j (z y : Name J (B.card+1)), (∀ v ∈ U, z v = y v) →
    (a.a i j).useAt z = (a.a i j).useAt y ∧ (a.a i j).rep z = (a.a i j).rep y
  sub : U ⊆ H
  moves : ∀ i, ∀ v ∈ U, ∀ k ∈ P i, v*k ∈ H
  sub' : H ⊆ C
  near : B*H ⊆ C

theorem focus [Countable J] [Finite I] (Z : Chart c P R M) : Nonempty (Focus c P R M) := by
  letI := Fintype.ofFinite I
  let L := Finset.univ.biUnion R
  let V := Finset.univ.biUnion P
  have hL (i) : R i ⊆ L := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have hV (i) : P i ⊆ V := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  let W := Z.T ∪ L*V*L⁻¹
  let B := symmList W
  have hB : Z.T ⊆ B := fun _ h => in_symmList (Finset.mem_union_left _ h)
  let b := Z.board (B.card+1) (Nat.add_le_add_right (Finset.card_le_card hB) _)
  let a : Board c P R M B (B.card+1) :=
    ⟨b.a,b.cover,b.mem,fun i j K h z hz =>
      b.ok i j K h z ⟨hz.coset,fun _ hs => hz.detect (hB hs)⟩⟩
  let f (z : Name J (B.card+1)) (u : Σ i, Fin (c i)) :=
    ((a.a u.1 u.2).useAt z,(a.a u.1 u.2).rep z)
  obtain ⟨Y,hY⟩ := reads_pi (u := f) (fun u =>
    (a.a u.1 u.2).sr.pair (a.a u.1 u.2).rr)
  let U := L ∪ Y
  let H := U ∪ U*V
  refine ⟨B,by simp [B,symmList],inv_symmList W,?_,a,U,H,H ∪ B*H,?_,?_,
    Finset.subset_union_left,?_,Finset.subset_union_left,Finset.subset_union_right⟩
  · intro i v hv w hw k hk
    exact in_symmList (Finset.mem_union_right _ (Finset.mul_mem_mul
      (Finset.mul_mem_mul (hL i hw) (hV i hk)) (Finset.inv_mem_inv (hL i hv))))
  · exact fun i => (hL i).trans Finset.subset_union_left
  · intro i j z y h
    have e := hY z y (fun g hg => by simpa only [Name.shift] using h g (Finset.mem_union_right _ hg))
    exact Prod.mk.inj (congrFun e ⟨i,j⟩)
  · exact fun i _ h _ k => Finset.mem_union_right _ (Finset.mul_mem_mul h (hV i k))

end SolvableHyperfinite.Charts
