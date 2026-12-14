import SolvableProof.Colors
import Mathlib.GroupTheory.QuotientGroup.Defs

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

/-- A valid name gives the same letter on a coset and distinguishes
distinct cosets joined by any of the specified left multiplications. -/
structure Valid (K : Subgroup J) (T : Finset J) (z : Name J p) : Prop where
  coset : ∀ ⦃v w : J⦄, v⁻¹*w ∈ K → z v = z w
  detect : ∀ ⦃s : J⦄, s ∈ T → ∀ v : J, z v = z (s*v) → v⁻¹*(s*v) ∈ K

theorem Valid.fixes {K : Subgroup J} {T : Finset J} {z : Name J p}
    (h : Valid K T z) {v : J} (hv : v ∈ K) : v • z = z := by
  apply Name.ext
  intro i
  exact (h.coset (v := i) (w := i*v) (by simpa using hv)).symm

def cosetEdge (K : Subgroup J) (T : Finset J) (i : Fin T.card) (x : J ⧸ K) :=
  (layerEnum T i).val • x

theorem coset_symm (K : Subgroup J) {T : Finset J} (hi : ∀ s ∈ T, s⁻¹ ∈ T) :
    Symmetric (cosetEdge K T) := by
  intro i x _
  let g := layerEnum T i
  let j := (layerEnum T).symm ⟨g.val⁻¹,hi _ g.property⟩
  refine ⟨j,?_⟩
  simp only [cosetEdge,j,Equiv.apply_symm_apply,g,inv_smul_smul]

theorem extend [Countable J] (K : Subgroup J) {T : Finset J} (hi : ∀ s ∈ T, s⁻¹ ∈ T)
    (hp : T.card+1 ≤ p)
    (C : Finset J) (z : Name J p)
    (hc : ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ K → z v = z w)
    (hd : ∀ s ∈ T, ∀ v ∈ C, ∀ w ∈ C,
      (s*v)⁻¹*w ∈ K → z v = z w → v⁻¹*(s*v) ∈ K) :
    ∃ z' : Name J p, Valid K T z' ∧ ∀ v ∈ C, z' v = z v := by
  let D : Set (J ⧸ K) := {x | ∃ g ∈ C, (g : J ⧸ K) = x}
  let rep := fun x : J ⧸ K => if h : x ∈ D then (h : ∃ g ∈ C, (g : J ⧸ K) = x).choose else 1
  let f := fun x => z (rep x)
  have hg (v : J) (hv : v ∈ C) : f (v : J ⧸ K) = z v := by
    have h : (v : J ⧸ K) ∈ D := ⟨v,hv,rfl⟩
    have he := (show ∃ g ∈ C, (g : J ⧸ K) = v from h).choose_spec
    unfold f rep
    rw [dif_pos h]
    exact hc _ he.1 _ hv (QuotientGroup.eq.mp he.2)
  have hf : ProperOn (cosetEdge K T) D f := by
    intro i x hx hy hn e
    obtain ⟨v,hv,rfl⟩ := hx
    obtain ⟨w,hw,hq⟩ := hy
    let s := layerEnum T i
    have hsw : (s.val*v : J ⧸ K) = w := hq.symm
    rw [← hq,hg v hv,hg w hw] at e
    have h := hd _ s.property v hv w hw (QuotientGroup.eq.mp hsw) e
    exact hn (QuotientGroup.eq.mpr h).symm
  letI : Countable (J ⧸ K) := Function.Surjective.countable
    (f := fun v : J => (v : J ⧸ K)) QuotientGroup.mk_surjective
  obtain ⟨f',hf',he⟩ := extend_properOn _ (coset_symm K hi) hp D f hf
  let z' : Name J p := ⟨fun g => f' (g : J ⧸ K)⟩
  refine ⟨z',⟨?_,?_⟩,fun v h => (he _ ⟨v,h,rfl⟩).trans (hg _ h)⟩
  · intro v w h
    exact congrArg f' (QuotientGroup.eq.mpr h)
  · intro s hs v hv
    by_contra hn
    let i := (layerEnum T).symm ⟨s,hs⟩
    have hm : cosetEdge K T i (v : J ⧸ K) = (↑(s*v) : J ⧸ K) := by
      unfold cosetEdge i
      rw [Equiv.apply_symm_apply]
      rfl
    apply hf' i (v : J ⧸ K)
    · rw [hm]
      exact fun eq => hn (QuotientGroup.eq.mp eq.symm)
    · rw [hm]
      exact hv

/-- It suffices to check equality in the patch with one extra layer
of neighbors. -/
theorem extend_one [Countable J] (K : Subgroup J) {T : Finset J}
    (hi : ∀ s ∈ T, s⁻¹ ∈ T) (hp : T.card+1 ≤ p)
    (C A : Finset J) (hCA : C ⊆ A) (hTA : T*C ⊆ A) (z : Name J p)
    (hc : ∀ v ∈ A, ∀ w ∈ A, v⁻¹*w ∈ K → z v = z w)
    (hd : ∀ s ∈ T, ∀ v ∈ C, z v = z (s*v) → v⁻¹*(s*v) ∈ K) :
    ∃ z' : Name J p, Valid K T z' ∧ ∀ v ∈ C, z' v = z v := by
  apply extend K hi hp C z (fun v hv w hw => hc v (hCA hv) w (hCA hw))
  intro s hs v hv w hw h e
  exact hd s hs v hv (e.trans (hc _ (hTA (Finset.mul_mem_mul hs hv)) _ (hCA hw) h).symm)

end SolvableHyperfinite.Charts
