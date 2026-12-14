import SolvableProof.GridTower

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite Paint
open scoped Classical Pointwise IsMulCommutative
universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]

def size (D : Subgroup G) := (abelianRank D+1)*2^abelianRank D

theorem size_pos (D : Subgroup G) : 0 < size D := by unfold size; positivity

/-- A finite rule. Outside the exceptional patches the representative
handles the horizontal test F, and each patch handles the ambient test S. -/
structure Rule (f : X → Y) (F S L₀ L₁ : Finset G) (k : ℕ) where
  extra : Fin k → Patch f S L₁
  rep : X → G
  rr : Reads G f rep
  mem : ∀ x, rep x ∈ L₀
  agree : ∀ x d, d ∈ F →
    (∀ j, ¬ (extra j).supp x) → (∀ j, ¬ (extra j).supp (d • x)) →
    f (rep x • x) = f (rep (d • x) • d • x)

variable {D A : Subgroup G}

/-- The finite-observation grid theorem. In particular both lists of
moves and the family count are chosen before the alphabet, action or input. -/
theorem grid [A.Normal] [IsMulCommutative A] (hDA : D ≤ A) (hD : D.FG)
    (F S : Finset G) (hF : ∀ g ∈ F, g ∈ D) :
    ∃ L₀ L₁ : Finset G, (∀ g ∈ L₀, g ∈ D) ∧ (∀ g ∈ L₁, g ∈ A) ∧
      ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y),
        Nonempty (Rule f F S L₀ L₁ (size D)) := by
  letI : IsMulCommutative D := isMulCommutative_subgroup_le hDA
  letI : Group.FG D := (Group.fg_iff_subgroup_fg D).mpr hD
  obtain ⟨B,hB⟩ := alphabet F hF
  let S' := insert 1 (S ∪ S⁻¹)
  have hS : S ⊆ S' := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have hi (s : G) (hs : s ∈ S') : s⁻¹ ∈ S' := by
    rcases Finset.mem_insert.mp hs with rfl|h
    · simp [S']
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_union_right _ (Finset.inv_mem_inv h)
    · exact Finset.mem_union_left _ (Finset.mem_inv'.mp h)
  obtain ⟨L₁,L,h₁,h⟩ := tower hDA B S' (by simp [S']) hi (abelianRank D+1) 0 1 (by omega)
  refine ⟨L.image D.subtype,L₁,?_,h₁,?_⟩
  · intro g hg
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hg
    exact d.property
  intro X _ Y _ f
  obtain ⟨V,⟨w⟩⟩ := h L₁ L (fun _ h => h) (fun _ h => h) X Y f
  let I := Fin (abelianRank D+1) × Parity D
  have hCard : Fintype.card I = size D := by
    simp only [I,Parity,Axis,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,size]
  let e := Fintype.equivFinOfCardEq hCard
  let p (i : Fin (size D)) := w.patches (e.symm i).1 (e.symm i).2
  let q (i : Fin (size D)) : Patch f S L₁ :=
    ⟨(p i).supp,(p i).rep,(p i).sr,(p i).rr,(p i).inList,
      fun x s hs => (p i).same x s (hS hs)⟩
  have clr (x : X) (h : ∀ i, ¬ (q i).supp x) (j) : clear (w.patches j) x := by
    intro β
    simpa only [q,p,Equiv.symm_apply_apply] using h (e (j,β))
  refine ⟨⟨q,_,w.rr.comp D.subtype,fun x => Finset.mem_image_of_mem _ (w.mem x),?_⟩⟩
  intro x d hd hx hy
  obtain ⟨a,ha,rfl⟩ := hB d hd
  exact w.agree x a (isWord_single ha) (clr _ hx) (clr _ hy) (Nat.zero_le _) (Nat.zero_le _)

end SolvableHyperfinite.Grid
