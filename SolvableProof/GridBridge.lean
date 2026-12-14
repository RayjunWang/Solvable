import SolvableProof.GridSweep

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


private def symmetrize {G : Type*} [Group G] [DecidableEq G] (U : Finset G) :=
  U ∪ U⁻¹

private theorem subset_symmetrize {G : Type*} [Group G] [DecidableEq G] (U : Finset G) :
    U ⊆ symmetrize U := Finset.subset_union_left

private theorem symmetrize_inv {G : Type*} [Group G] [DecidableEq G] {U : Finset G}
    {g : G} (hg : g ∈ symmetrize U) : g⁻¹ ∈ symmetrize U := by
  rcases Finset.mem_union.mp hg with hg | hg
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv hg)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp hg)

theorem isMulCommutative_subgroup_le {G : Type*} [Group G]
    {A D : Subgroup G} [IsMulCommutative A] (h : D ≤ A) : IsMulCommutative D :=
  IsMulCommutative.of_comm (fun u v => Subtype.ext
    (congrArg (fun a : A => a.val) (mul_comm' (Subgroup.inclusion h u) (Subgroup.inclusion h v))))

theorem alphabet [Group.FG D] (F : Finset G) (hF : ∀ g ∈ F, g ∈ D) :
    ∃ B : Alphabet D, ∀ g ∈ F, ∃ d : D, d ∈ B.letters ∧ d.val = g := by
  obtain ⟨B,hB⟩ := Group.fg_def.mp (inferInstance : Group.FG D)
  let U := F.attach.image (fun g : F => (⟨g.val,hF g.val g.property⟩ : D))
  let C := symmetrize (B ∪ U)
  have hgen : Subgroup.closure (C : Set D) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hB]
    exact Subgroup.closure_mono (fun _ hg => subset_symmetrize _ (Finset.mem_union_left _ hg))
  refine ⟨⟨C,fun _ hg => symmetrize_inv hg,hgen⟩,fun g hg => ?_⟩
  exact ⟨⟨g,hF g hg⟩,subset_symmetrize _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨⟨g,hg⟩,Finset.mem_attach _ _,rfl⟩)),rfl⟩

theorem have_sweep [Group.FG D] {A : Subgroup G} [IsMulCommutative A] [A.Normal]
    (hDA : D ≤ A) (B : Alphabet D) (S : Finset G) (hs : 1 ∈ S)
    (hi : ∀ s ∈ S, s⁻¹ ∈ S) (L₀ : Finset G) (hL₀ : ∀ g ∈ L₀, g ∈ A)
    (t b : ℕ) : Nonempty (Sweep A B S L₀ t b) := by
  let Bd := B.letters
  have hBd := B.inv
  have hGen := B.gen
  let K := L₀ ∪ S.biUnion (fun s => Bd.image (fun d : D => s * d.val * s⁻¹))
  let H := Subgroup.closure (K : Set G)
  have hHA : H ≤ A := by
    apply (Subgroup.closure_le A).mpr
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact hL₀ _ hg
    · obtain ⟨s, _, hgs⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hgs
      exact (inferInstance : A.Normal).conj_mem _ (hDA d.property) s
  letI : IsMulCommutative H := isMulCommutative_subgroup_le hHA
  letI : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr ⟨K, rfl⟩
  have hKh (g : G) (hg : g ∈ K) : g ∈ H := Subgroup.subset_closure hg
  obtain ⟨C,hC⟩ := alphabet K hKh
  have hBhMem (g : H) (hg : g.val ∈ K) : g ∈ C.letters := by
    obtain ⟨d,hd,he⟩ := hC _ hg
    exact (Subtype.ext he : d = g) ▸ hd
  have heMem (s : S) (d : D) : s.val * d.val * s.val⁻¹ ∈ H := by
    have him : (MulAut.conj s.val).toMonoidHom.comp D.subtype d =
        s.val * d.val * s.val⁻¹ := rfl
    rw [← him]
    have hWord : ∃ r, IsWord Bd r d :=
      (exists_isWord_iff_mem_closure hBd _).mpr (hGen ▸ Subgroup.mem_top _)
    obtain ⟨r, hr⟩ := hWord
    exact word_mem_subgroup H (fun _ hg => hKh _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s.val, s.property, hg⟩)))
      (word_map ((MulAut.conj s.val).toMonoidHom.comp D.subtype)
        (fun g hg => Finset.mem_image_of_mem _ hg) hr)
  let e (s : S) : D →* H :=
    ((MulAut.conj s.val).toMonoidHom.comp D.subtype).codRestrict H (heMem s)
  have hWord (s : S) (d : D) (hd : d ∈ Bd) : e s d ∈ C.letters :=
    hBhMem _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s.val, s.property, Finset.mem_image_of_mem _ hd⟩))
  let E : Bridge B S C := ⟨hs,e,fun _ _ => rfl,hWord⟩
  refine sweep_of_bridge hHA hDA E hi ?_ t b
  intro g hg
  obtain ⟨a,ha,he⟩ := hC _ (Finset.mem_union_left _ hg)
  exact ⟨a,isWord_single ha,he⟩

end SolvableHyperfinite.Grid
