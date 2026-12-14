import SolvableProof.GridBarrier

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


def shift {S : Finset G} (s : ↥S × ↥S) := s.2.val * s.1.val⁻¹

def tests (f : X → Y) (S L U : Finset G) (x : X) : Finset (↥S × ↥S) :=
  Finset.univ.filter (fun i => ∃ e ∈ L, Agree f U (shift i • x) (e • x))

theorem test_iff {L U : Finset G} {x : X} {s : ↥S × ↥S} :
    s ∈ tests f S L U x ↔ ∃ e ∈ L, Agree f U (shift s • x) (e • x) := by
  simp only [tests,Finset.mem_filter,Finset.mem_univ,true_and]

theorem tests_r (f : X → Y) (S L U : Finset G) : Reads G f (tests f S L U) := by
  let P := fun (x : X) (i : ↥S × ↥S) (e : L) => Agree f U (shift i • x) (e.val • x)
  have hr := reads_pi (u := fun x i => ∃ e : L, P x i e)
    (fun i => reads_ex (u := fun x e => P x i e) (fun e => reads_agree f U _ _))
  refine reads_lift hr ?_
  intro x y h
  ext i
  simp only [test_iff]
  have hh := iff_of_eq (congrFun h i)
  constructor
  · rintro ⟨e,he,ha⟩
    obtain ⟨v,hv⟩ := hh.mp ⟨⟨e,he⟩,ha⟩
    exact ⟨v.val,v.property,hv⟩
  · rintro ⟨e,he,ha⟩
    obtain ⟨v,hv⟩ := hh.mpr ⟨⟨e,he⟩,ha⟩
    exact ⟨v.val,v.property,hv⟩

def Ready (f : X → Y) (S L U L' U' : Finset G) (x : X) :=
  tests f S L' U' x ⊆ tests f S L U x

theorem ready_r (f : X → Y) (S L U L' U' : Finset G) :
    Reads G f (Ready f S L U L' U') :=
  ((tests_r f S L' U').pair (tests_r f S L U)).comp (fun a => a.1 ⊆ a.2)

theorem ready_of_counts {x : X} {L U L' U' : Finset G} {j : ℕ}
    (hl : L ⊆ L') (hu : U' ⊆ U)
    (h : j ≤ (tests f S L U x).card) (h' : (tests f S L' U' x).card ≤ j) :
    Ready f S L U L' U' x := by
  have hs : tests f S L U x ⊆ tests f S L' U' x := by
    intro s hs
    obtain ⟨e,he,hx⟩ := test_iff.mp hs
    exact test_iff.mpr ⟨e,hl he,hx.mono hu⟩
  exact (Finset.eq_of_subset_of_card_le hs (h'.trans h)).symm.subset

/-- A finite enlargement of the repair list transports a positive test back
along every short horizontal word. -/
theorem enlarge_tests {A : Subgroup G} [A.Normal] (hDA : D ≤ A)
    (B : Alphabet D) (S L : Finset G) (hL : ∀ e ∈ L, e ∈ A) (r : ℕ) :
    ∃ L' : Finset G, (∀ e ∈ L', e ∈ A) ∧ ∀ (s : ↥S × ↥S) (e : G), e ∈ L →
      ∀ d, B.W r d → ((shift s)*d.val*(shift s)⁻¹)⁻¹ * e * d.val ∈ L' := by
  let u := fun t : (↥S × ↥S) × ↥L × ↥(B.F r) =>
    ((shift t.1)*t.2.2.val.val*(shift t.1)⁻¹)⁻¹ * t.2.1.val * t.2.2.val.val
  refine ⟨Finset.univ.image u,?_,?_⟩
  · intro v hv
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
    have hd := hDA t.2.2.val.property
    exact A.mul_mem (A.mul_mem (A.inv_mem
      (Subgroup.Normal.conj_mem inferInstance _ hd _)) (hL _ t.2.1.property)) hd
  · intro s e he d hd
    exact Finset.mem_image.mpr ⟨(s,⟨e,he⟩,⟨d,B.mem.mpr hd⟩),Finset.mem_univ _,rfl⟩

theorem transport_tests {L L' : Finset G} {r : ℕ}
    (hL : ∀ (s : ↥S × ↥S) (e : G), e ∈ L →
      ∀ d, B.W r d → ((shift s)*d.val*(shift s)⁻¹)⁻¹ * e * d.val ∈ L')
    (f : X → Y) (U' : Finset G) :
    ∀ᶠ U : Finset G in atTop, ∀ x d, B.W r d → tests f S L U (d • x) ⊆ tests f S L' U' x := by
  have ht : ∀ᶠ U : Finset G in atTop, ∀ s : ↥S × ↥S, ∀ d ∈ B.F r,
      ∀ x y, Agree f U x y →
        Agree f U' (((shift s)*d.val*(shift s)⁻¹)⁻¹ • x) (((shift s)*d.val*(shift s)⁻¹)⁻¹ • y) :=
    eventually_all.mpr (fun _ => (eventually_all_finset _).mpr (fun _ _ => agree_move _ _ _))
  filter_upwards [ht] with U hu x d hd s hs
  obtain ⟨e,he,h⟩ := test_iff.mp hs
  refine test_iff.mpr ⟨_,hL s e he d hd,?_⟩
  have hh := hu s d (B.mem.mpr hd) _ _ h
  have heq : (((shift s)*d.val*(shift s)⁻¹)⁻¹ : G) • (shift s • (d • x)) = shift s • x := by
    change _ • (_ • (d.val • x)) = _
    rw [← mul_smul,← mul_smul]
    simp [mul_assoc]
  rw [heq] at hh
  simpa only [mul_smul] using! hh

end SolvableHyperfinite.Grid
