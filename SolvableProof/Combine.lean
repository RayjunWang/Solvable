import SolvableProof.Extra

set_option autoImplicit false
set_option maxHeartbeats 1300000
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

open PaletteBox Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

variable {F S V Y T : Finset G}
variable {P R : I → Finset J} {c : I → ℕ} {M : Set (Subgroup J)}

namespace Focus

variable (Z : Focus c P R M) {W : Layout ρ L Z.B Z.C n}

variable {P' : Option I → Finset G} {M' : Set (Subgroup G)} [Countable J] [Finite I]

def childCounts (c : I → ℕ) (d : ℕ) (i : Option I) := i.elim d c

def childReps (W : Layout ρ L Z.B Z.C n) (V Y : Finset G) (i : Option I) :=
  i.elim (Y * W.liftSites) (fun j => V * (R j).image W.σ)

theorem combine (W : Layout ρ L Z.B Z.C n)
    (hk : ∀ K ∈ M', K.map ρ ∈ M ∧ Returns ρ L n Z.C K)
    (hp : ∀ i, ∀ g ∈ P' (some i), ρ g ∈ P i ∧ Span ρ.ker L n g) :
    ∃ V Y : Finset G, (∀ g ∈ V, g ∈ W.D) ∧
      Nonempty (Chart (childCounts c (Grid.size W.D)) P' (Z.childReps W V Y) M') := by
  letI := Fintype.ofFinite I
  let F := Finset.univ.biUnion (fun i => P' (some i))
  obtain ⟨V,Y,T,hV,h1,hi,h⟩ := station W F (P' none)
  refine ⟨V,Y,hV,⟨T,h1,hi,?_⟩⟩
  intro q _
  apply Classical.choice
  obtain ⟨a⟩ := h q
  choose e he using a.extra
  let A : ∀ i, Fin (childCounts c (Grid.size W.D) i) → Piece G q
    | none => e
    | some i => Z.old a i
  refine ⟨⟨A,?_,?_,?_⟩⟩
  · intro z
    by_cases hx : a.clear z
    · obtain ⟨i,j,hj⟩ := Z.a.cover (a.reduced z)
      exact ⟨some i,j,hx,hj⟩
    · unfold Station.clear at hx
      push Not at hx
      obtain ⟨w,hw,j,hj⟩ := hx
      exact ⟨none,j,(he j).1 z |>.mpr ⟨w,hw,hj⟩⟩
  · rintro (_|i) j
    · exact (he j).2.1
    · exact Z.old_mem a i j
  rintro (_|i) j K hK z hz g
  · exact (he j).2.2 z g
  intro hx hy hg
  have hf : g ∈ F := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩
  obtain ⟨hM,hr⟩ := hk K hK
  obtain ⟨hP,hb⟩ := hp i g hg
  exact Z.old_ok a i j hM hr hz ⟨hf,hb⟩ hP hx hy

end Focus

end SolvableHyperfinite.Charts
