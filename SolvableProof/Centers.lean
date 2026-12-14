import SolvableProof.Local
import MetabelianProof.PaletteLattice
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
noncomputable section
namespace SolvableHyperfinite

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring

variable {G X Y : Type*} [Group G] [MulAction G X] {f : X → Y}
  {p : ℕ} (B : Finset G) (q : X → Fin p)

/-- Simultaneously keep all ties when selecting centers of a given priority. -/
private def keep : ℕ → X → Prop
  | 0 => fun _ => False
  | n+1 => fun x => keep n x ∨ ((q x).val = n ∧ ¬ ∃ g : B, keep n (g.val • x))

theorem select_centers (h₁ : 1 ∈ B) (hi : ∀ g ∈ B, g⁻¹ ∈ B) (hq : Reads G f q) :
    ∃ v : X → B, Reads G f v ∧
      ∀ x y, moveRel (B : Set G) ((v x).val • x) ((v y).val • y) →
        q ((v x).val • x) = q ((v y).val • y) := by
  classical
  have hread (n : ℕ) : Reads G f (keep B q n) := by
    induction n with
    | zero => exact reads_const _ _ _
    | succ n ih =>
      have hx := reads_ex (u := fun x (g : B) => keep B q n (g.val • x))
        (fun g => ih.move g.val)
      exact ih.prop ((hq.comp (fun z => z.val = n)).prop (hx.comp Not) And) Or
  have cover (n : ℕ) (x : X) (h : (q x).val < n) : ∃ g : B, keep B q n (g.val • x) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hx : ∃ g : B, keep B q n (g.val • x)
      · obtain ⟨g,hg⟩ := hx
        exact ⟨g,Or.inl hg⟩
      · have he : (q x).val = n := by
          by_contra hn
          exact hx (ih (by omega))
        refine ⟨⟨1,h₁⟩,Or.inr ?_⟩
        simp only [one_smul]
        exact ⟨he,hx⟩
  have sep (n : ℕ) (x y : X) (hx : keep B q n x) (hy : keep B q n y)
      (hxy : moveRel (B : Set G) x y) : q x = q y := by
    induction n with
    | zero => exact False.elim hx
    | succ n ih =>
      obtain ⟨g,hg,he⟩ := hxy
      rcases hx with hx | ⟨hx,hn⟩ <;> rcases hy with hy | ⟨hy,hm⟩
      · exact ih hx hy
      · exact (hm ⟨⟨g⁻¹,hi g hg⟩,by simpa [← he] using hx⟩).elim
      · exact (hn ⟨⟨g,hg⟩,by simpa [he] using hy⟩).elim
      · exact Fin.ext (hx.trans hy.symm)
  obtain ⟨v,hv,hk⟩ := reads_choose (p := fun x (g : B) => keep B q p (g.val • x))
    (fun g => (hread p).move g.val) (fun x => cover p x (q x).isLt)
  exact ⟨v,hv,fun x y => sep p _ _ (hk x) (hk y)⟩

theorem reads_greedy_colors (B : Finset G) (hi : ∀ g ∈ B, g⁻¹ ∈ B)
    {u : X → Y} {Z : Type*} [Finite Z] {w : X → Z} (hw : Reads G u w) :
    ∃ q : X → Fin (B.card+1), Reads G u q ∧
      ∀ x : X, ∀ g ∈ B, q x = q (g • x) → w x = w (g • x) := by
  classical
  let s := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let e := fun (i : Fin B.card) (x : X) => (s i).val • x
  have sym : Symmetric e := by
    intro i x _
    obtain ⟨j,hj⟩ := s.surjective ⟨(s i).val⁻¹,hi _ (s i).property⟩
    exact ⟨j,by simp [e,hj]⟩
  letI := Fintype.ofFinite Z
  let k := Fintype.equivFin Z
  let seed := fun x => (k (w x)).val
  refine ⟨greedyColor e seed,reads_greedy (fun i => (s i).val)
    (hw.comp (fun z => (k z).val)) (fun x => (k (w x)).isLt),?_⟩
  intro x g hg he
  obtain ⟨i,hi'⟩ := s.surjective ⟨g,hg⟩
  have he' : e i x = g • x := by simp [e,hi']
  rw [← he'] at he ⊢
  exact k.injective (Fin.ext (by_contra fun hn => greedy_preserves e sym seed i x hn he))

/-- Pass from packing points to packing values, even when the centers are not unique. -/
theorem image_card_of_sep {Z : Type*} [DecidableEq Z] (u : X → Z) (U : Finset X) (n : ℕ)
    (h : ∀ D : Finset X, D ⊆ U → Set.InjOn u D → D.card ≤ n) : (U.image u).card ≤ n := by
  classical
  let T := U.image u
  have hs (z : T) : ∃ x, x ∈ U ∧ u x = z.val := Finset.mem_image.mp z.property
  choose v hv hu using hs
  let D := Finset.univ.image v
  have hi : Function.Injective v := by
    intro a b he
    exact Subtype.ext ((hu a).symm.trans ((congrArg u he).trans (hu b)))
  have hd : D.card = T.card := by
    simp only [D,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe]
  change T.card ≤ n
  rw [← hd]
  apply h
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact hv z
  · intro x hx y hy he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg v (Subtype.ext ((hu a).symm.trans (he.trans (hu b))))

end SolvableHyperfinite
