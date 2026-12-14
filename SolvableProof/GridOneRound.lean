import SolvableProof.GridBatch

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


variable {p T t' b' R : ℕ} {L F L' h η : Finset G}

theorem k_moves (C : Alphabet H) (N : ℕ) (f : X → Y) (W : Finset G) :
    ∀ᶠ V : Finset G in atTop, ∀ (x : X) a, C.W N a →
      ∀ g : H, Agree f V (g.val • x) x → Agree f W (g.val • a.val • x) (a.val • x) := by
  filter_upwards [agree_moves f W ((C.F N).image H.subtype)] with V hv x a ha g hg
  have h := hv _ (Finset.mem_image_of_mem H.subtype (C.mem.mpr ha)) _ _ hg
  change Agree f W (a.val • g.val • x) (a.val • x) at h
  rwa [← mul_smul,← Subgroup.coe_mul,mul_comm,Subgroup.coe_mul,mul_smul] at h

theorem one_round [Finite Y] (E : Bridge B S C) (f : X → Y)
    (hN : T < N) (ht : t ≤ T) (hr : N ≤ R)
    (hF : ∀ a, C.W (2*N) a → a.val ∈ F)
    (hL : ∀ g ∈ L, ∃ b, C.W 1 b ∧ b.val = g)
    (hb : Batch E t T p b b' N) (hp : Packed C S L' N p X Y)
    (he : E.Enough T t') (h η W' : Finset G)
    (L'' : Finset G) (hl : L' ⊆ L'') :
    ∃ W, ∀ᶠ U : Finset G in atTop,
      Run B S F t t' h R N b b' f (Ready f S L U L'' η)
        (fun x => ¬ C.K f T W x < C.K f (20*N) W' x) := by
  obtain ⟨μ,hlo,hμ⟩ := ((E.lower he N (2*R) f h).and (k_moves C N f W')).exists
  obtain ⟨m,hm⟩ := make_net C.letters C.inv T N f μ
  obtain ⟨V,hV,hV'⟩ := (hm.and (eventually_ge_atTop μ)).exists
  obtain ⟨W,hW⟩ := (k_moves C N f V).exists
  obtain ⟨q,hq,hq'⟩ := hp f η
  have col : RoundColor C S L'' η N f q := by
    intro z i a b ha hb hq
    obtain ⟨e,he,h⟩ := test_iff.mp (hq' z i a b ha hb hq)
    exact test_iff.mpr ⟨e,hl he,h⟩
  refine ⟨W,?_⟩
  filter_upwards [m.shorts] with U hu
  let v := fun i : Times C T p =>
    scheduled E i.1.val T V m (by omega) hL hu hq col i.2.1 i.2.2
  have hv (i : Times C T p) : (v i).Valid t t' h (2*R) :=
    View.valid ht hlo hV' (fun _ hz => hz.2.2.1)
  refine (hb R hr F hF X Y f _ t' h v hv).restrict ?_
  intro x hbad
  obtain ⟨a,ha,hz⟩ := m.covers x
  let z := a.val • x
  have hi : C.K f T W x ≤ C.K f T V z := by
    apply Subgroup.closure_mono
    intro d hd
    obtain ⟨hw,hh⟩ := C.small_mem.mp hd
    exact C.small_mem.mpr ⟨hw,hW x a ha d hh⟩
  have hmid : (C.small f (20*N) μ z : Set H) ⊆ C.K f (20*N) W' x := by
    intro d hd
    obtain ⟨hw,hh⟩ := C.small_mem.mp hd
    apply Subgroup.subset_closure
    refine C.small_mem.mpr ⟨hw,?_⟩
    have hu' := hμ z _ (C.inverse ha) d hh
    simpa only [z,Subgroup.coe_inv,inv_smul_smul] using hu'
  have hsub : C.K f T V z ≤ C.K f (20*N) W' x := by
    apply (Subgroup.closure_le _).mpr
    intro d hd
    obtain ⟨hw,hh⟩ := C.small_mem.mp hd
    exact hmid (C.small_mem.mpr ⟨C.mono (by omega) hw,hh.mono hV'⟩)
  have heq : C.K f (20*N) W' x ≤ C.K f T W x :=
    by_contra (fun hn => hbad (lt_of_le_not_ge (hi.trans hsub) hn))
  have hs : Stable C.letters T N f μ V z := fun _ hd => hi (heq (hmid hd))
  let i : Times C T p := (⟨_,C.k_mem f T V z⟩,⟨_,hV z hs⟩,q z)
  exact ⟨i,a⁻¹,C.inverse ha,z,⟨hz,hs,rfl,rfl,rfl⟩,by simp [z]⟩

end SolvableHyperfinite.Grid
