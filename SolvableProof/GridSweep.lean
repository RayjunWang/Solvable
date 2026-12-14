import SolvableProof.GridSeries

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


variable {A : Subgroup G} [A.Normal] [IsMulCommutative A]

/-- One sweep of all round slots. Varying the requested observation or
increasing the final inspection radius does not change the output lists. -/
structure Sweep (A : Subgroup G) (B : Alphabet D) (S L : Finset G) (t b : ℕ) where
  out : ℕ
  height : ℕ
  limit : ℕ
  offsets : Finset G
  next : Finset G
  inA : ∀ a ∈ offsets, a ∈ A
  nextA : ∀ a ∈ next, a ∈ A
  play : ∀ R ≥ height, ∀ t' ≥ limit, ∀ F : Finset G, offsets ⊆ F →
    ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (h W : Finset G),
    ∃ U L' η, L ⊆ L' ∧ η ⊆ U ∧
      (∀ x d, B.W (height+1) d → tests f S L' η (d • x) ⊆ tests f S next W x) ∧
      Run B S F t t' h R height b out f (Ready f S L U L' η) (fun _ => True)

theorem sweep_of_bridge [Group.FG D] [Group.FG H] {L : Finset G}
    (hHA : H ≤ A) (hDA : D ≤ A) (E : Bridge B S C) (hi : ∀ s ∈ S, s⁻¹ ∈ S)
    (hL : ∀ g ∈ L, ∃ b, C.W 1 b ∧ b.val = g) (t b : ℕ) :
    Nonempty (Sweep A B S L t b) := by
  obtain ⟨p,hp⟩ := prepared_pack hHA C S
  obtain ⟨z,hz⟩ := series E hi t p b
  obtain ⟨n,hs⟩ := z.valid_all
  let M := (Finset.range n).sup z.N
  have hm (i) (h : i < n) : z.N i ≤ M := Finset.le_sup (f := z.N) (Finset.mem_range.mpr h)
  choose Q hQ pk using hp
  let L' := L ∪ (Finset.range n).biUnion (fun i => Q (z.N i))
  have hl : L ⊆ L' := Finset.subset_union_left
  have hl' (g : G) (hg : g ∈ L') : g ∈ A := by
    rcases Finset.mem_union.mp hg with hg|hg
    · obtain ⟨c,_,rfl⟩ := hL _ hg
      exact hHA c.property
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hg
      exact hQ _ g hi
  obtain ⟨L'',hA,htr⟩ := enlarge_tests hDA B S L' hl' (M+1)
  have ht : ∀ᶠ t' : ℕ in atTop, ∀ i ∈ Finset.range n, E.Enough (z.T i) t' :=
    (eventually_all_finset _).mpr (fun _ _ => E.enough _)
  obtain ⟨lim,hlim⟩ := eventually_atTop.1 ht
  refine ⟨⟨z.cost n,M,lim,(C.F (2*M)).image H.subtype,L'',?_,hA,?_⟩⟩
  · intro a ha
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp ha
    exact hHA d.property
  intro R hr t' ht F hF X _ Y _ f h W
  have hpk (i : ℕ) (hi : i < n) : Packed C S L' (z.N i) p X Y := by
    intro f U
    obtain ⟨q,hq,hq'⟩ := pk (z.N i) X Y f U
    refine ⟨q,hq,?_⟩
    intro x j a b ha hb he
    obtain ⟨e,he',hx⟩ := test_iff.mp (hq' x j a b ha hb he)
    exact test_iff.mpr ⟨e,Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,he'⟩),hx⟩
  obtain ⟨η,hη⟩ := (transport_tests htr f W).exists
  obtain ⟨w,_,hw⟩ := z.run_prefix f h η hr hL hm
    (fun a ha => hF (Finset.mem_image_of_mem _ (C.mem.mpr ha))) hpk
    (fun i hi => hlim t' ht i (Finset.mem_range.mpr hi)) ∅
  obtain ⟨U,hu,hU⟩ := (hw.and (eventually_ge_atTop η)).exists
  rw [hz] at hu
  exact ⟨U,L',η,hl,hU,hη,hu.restrict (fun x _ => hs X Y f w x)⟩

end SolvableHyperfinite.Grid
