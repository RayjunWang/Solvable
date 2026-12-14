import MetabelianProof.CutIntegral
import MetabelianProof.CutWord
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite Cut PaletteWord Set Filter
open scoped Classical

variable {D H J : Type*} [CommGroup D] [CommGroup H]

def spanQ (P : Subgroup D) : Submodule ℚ (Rationalized (Additive D)) :=
  Submodule.span ℚ (rationalize (Additive D) '' (P.toAddSubgroup : Set (Additive D)))

theorem spanQ_mem {P : Subgroup D} {g : D} :
    rationalize (Additive D) (Additive.ofMul g) ∈ spanQ P ↔
    ∃ n : ℕ, 0 < n ∧ g ^ n ∈ P :=
  rationalize_mem_span_iff P.toAddSubgroup (Additive.ofMul g)

theorem spanQ_le {P K : Subgroup D} :
    spanQ K ≤ spanQ P ↔ ∀ g ∈ K, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ P := by
  constructor
  · intro h g hg
    exact spanQ_mem.mp (h (Submodule.subset_span ⟨Additive.ofMul g,hg,rfl⟩))
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact spanQ_mem.mpr (h a.toMul ha)

theorem spanQ_mono {P K : Subgroup D} (h : K ≤ P) : spanQ K ≤ spanQ P :=
  spanQ_le.mpr (fun g hg => ⟨1,by decide,by simpa using h hg⟩)

def dim (P : Subgroup D) := Module.finrank ℚ (spanQ P)

variable [Group.FG D]

theorem dim_le (P : Subgroup D) : dim P ≤ abelianRank D := by
  haveI := finite_rationalized (Additive D)
  rw [← finrank_rationalized_eq_abelianRank]
  exact Submodule.finrank_le _

theorem dim_mono {P K : Subgroup D} (h : spanQ K ≤ spanQ P) : dim K ≤ dim P := by
  haveI := finite_rationalized (Additive D)
  exact Submodule.finrank_mono h

theorem spanQ_eq {P K : Subgroup D} (h : spanQ K ≤ spanQ P) (he : dim P ≤ dim K) :
    spanQ K = spanQ P := by
  haveI := finite_rationalized (Additive D)
  by_contra hn
  exact (Nat.not_lt_of_ge he) (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h hn))

theorem subgroup_wf (D : Type*) [CommGroup D] [Group.FG D] :
    WellFounded ((· > ·) : Subgroup D → Subgroup D → Prop) := by
  haveI := Module.Finite.iff_addGroup_fg.mpr (inferInstance : AddGroup.FG (Additive D))
  have h : WellFoundedGT (Submodule ℤ (Additive D)) := isNoetherian_iff'.mp inferInstance
  exact InvImage.wf (fun K : Subgroup D => K.toAddSubgroup.toIntSubmodule) h.wf

theorem subgroup_fg (K : Subgroup D) : K.FG := by
  haveI := Module.Finite.iff_addGroup_fg.mpr (inferInstance : AddGroup.FG (Additive D))
  exact K.fg_iff_add_fg.mpr
    (Submodule.fg_toAddSubgroup (IsNoetherian.noetherian K.toAddSubgroup.toIntSubmodule))

theorem finite_word_bound (B : Finset D) (hi : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    (hgen : Subgroup.closure (B : Set D) = ⊤) (U : Finset D) :
    ∃ r : ℕ, ∀ g ∈ U, IsWord B r g := by
  have hx (g : D) : ∃ r, IsWord B r g :=
    (exists_isWord_iff_mem_closure hi _).mpr (hgen ▸ Subgroup.mem_top _)
  exact ⟨U.sup (fun g => (hx g).choose),fun g hg => word_mono (fun _ h => h)
    (Finset.le_sup (f := fun g => (hx g).choose) hg) (hx g).choose_spec⟩

theorem inverse_bound {I : Type*} [Finite I] {B : Finset D}
    (hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    (hGen : Subgroup.closure (B : Set D) = ⊤)
    (ψ : D →* Multiplicative (I → ℤ)) (P : Subgroup D)
    (hKill : ∀ g ∈ P, ψ g = 1)
    (hTorsion : ∀ g, ψ g = 1 → ∃ n : ℕ, 0 < n ∧ g ^ n ∈ P)
    (M : ℕ) :
    ∃ C : ℕ, ∀ g : D, (∀ i, |(ψ g).toAdd i| ≤ (M : ℤ)) →
      ∃ w, IsWord B C w ∧ g / w ∈ P := by
  classical
  let ψ' : Additive D →+ (I → ℤ) := {
    toFun := fun a => (ψ a.toMul).toAdd
    map_zero' := by change (ψ 1).toAdd = 0; rw [map_one]; rfl
    map_add' := fun a b => by change (ψ (a.toMul * b.toMul)).toAdd = _; rw [map_mul]; rfl }
  have hKill' : ∀ g ∈ P.toAddSubgroup, ψ' g = 0 := by
    intro g hg
    change (ψ g.toMul).toAdd = 0
    rw [hKill g.toMul hg]
    rfl
  have hTorsion' : ∀ g, ψ' g = 0 → ∃ n : ℕ, 0 < n ∧ n • g ∈ P.toAddSubgroup := by
    intro g hg
    have he : ψ g.toMul = 1 := congrArg Multiplicative.ofAdd hg
    exact hTorsion _ he
  obtain ⟨V, hV⟩ := exists_coordinate_box_representatives ψ' P.toAddSubgroup hKill' hTorsion' M
  obtain ⟨C,hC⟩ := finite_word_bound B hB hGen (V.image Additive.toMul)
  refine ⟨C, fun g hg => ?_⟩
  obtain ⟨u,hu,hdiff⟩ := hV (Additive.ofMul g) hg
  exact ⟨u.toMul,hC _ (Finset.mem_image_of_mem _ hu),hdiff⟩

variable [Group.FG H] [Fintype J]

theorem exists_multiplicative_coordinates (e : J → D →* H) (K : Subgroup H) :
    ∃ φ : H →* Multiplicative (Fin (abelianRank D) → ℤ),
      (∀ h ∈ K, φ h = 1) ∧ ∀ j g, φ (e j g) = 1 →
        ∃ n : ℕ, 0 < n ∧ (e j g) ^ n ∈ K := by
  let e' (j : J) : Additive D →+ Additive H := {
    toFun := fun g => Additive.ofMul (e j g.toMul)
    map_zero' := by change Additive.ofMul (e j 1) = 0; rw [map_one]; rfl
    map_add' := fun a b => by
      change Additive.ofMul (e j (a.toMul * b.toMul)) = _
      rw [map_mul]
      rfl }
  have hRank (j : J) : Module.finrank ℚ (Rationalized (Additive D)) ≤ abelianRank D :=
    le_of_eq (finrank_rationalized_eq_abelianRank D)
  obtain ⟨φ', hk, ht⟩ := exists_integral_coordinates (fun _ : J => Additive D) e'
    K.toAddSubgroup (abelianRank D) hRank
  let φ : H →* Multiplicative (Fin (abelianRank D) → ℤ) := {
    toFun := fun h => Multiplicative.ofAdd (φ' (Additive.ofMul h))
    map_one' := by change Multiplicative.ofAdd (φ' 0) = 1; rw [map_zero]; rfl
    map_mul' := fun x y => by
      change Multiplicative.ofAdd (φ' (Additive.ofMul x + Additive.ofMul y)) = _
      rw [map_add]; rfl }
  refine ⟨φ, ?_, ?_⟩
  · intro g hg
    change Multiplicative.ofAdd (φ' (Additive.ofMul g)) = 1
    have hzero := hk (Additive.ofMul g) hg
    rw [hzero]
    rfl
  · intro j g hg
    have hz := congrArg Multiplicative.toAdd hg
    exact ht j (Additive.ofMul g) hz


theorem uniformize (I : Type*) [Finite I] {p : I → ℕ → Prop}
    (h : ∀ i, ∃ k, ∀ l ≥ k, p i l) :
    ∃ k, ∀ i l, k ≤ l → p i l := by
  letI := Fintype.ofFinite I
  choose k hk using h
  exact ⟨Finset.univ.sup k,fun i l hl =>
    hk i _ ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans hl)⟩

/-- A prescribed finite list of possibilities at each depth gives a uniform
stopping depth, even when the list at the next depth grows very quickly. -/
theorem chain_stop (T : ℕ → Finset (Subgroup D)) :
    ∃ n : ℕ, ∀ P : ℕ → Subgroup D, (∀ i, P i ∈ T i) → ∃ i < n, ¬ P i < P (i+1) := by
  let stops (K : Subgroup D) (k n : ℕ) :=
    ∀ P : ℕ → Subgroup D, (∀ i, P i ∈ T i) → P k = K → ∃ i < n, ¬ P i < P (i+1)
  have h (K : Subgroup D) (k : ℕ) : ∃ n, ∀ l ≥ n, stops K k l := by
    induction K using (subgroup_wf D).induction generalizing k with
    | h K ih =>
      have hn (z : T (k+1)) : ∃ n, ∀ l ≥ n, K < z.val → stops z.val (k+1) l := by
        by_cases hz : K < z.val
        · obtain ⟨n,hn⟩ := ih z.val hz (k+1)
          exact ⟨n,fun l hl _ => hn l hl⟩
        · exact ⟨0,fun _ _ hlt => (hz hlt).elim⟩
      obtain ⟨n,hN⟩ := uniformize _ hn
      refine ⟨max n (k+1),fun l hl P hp hk => ?_⟩
      by_cases he : P k < P (k+1)
      · exact hN ⟨_,hp (k+1)⟩ l (by omega) (hk ▸ he) P hp rfl
      · exact ⟨k,by omega,he⟩
  obtain ⟨n,hN⟩ := uniformize (T 0) (fun z => h z.val 0)
  exact ⟨n,fun P hp => hN ⟨_,hp 0⟩ n le_rfl P hp rfl⟩

end SolvableHyperfinite.Grid
