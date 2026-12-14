import SolvableProof.Layout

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

def symmList (V : Finset G) := insert 1 (V ∪ V⁻¹)

theorem in_symmList {V : Finset G} {g : G} (h : g ∈ V) : g ∈ symmList V :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

theorem inv_symmList (V : Finset G) (s : G) (hs : s ∈ symmList V) : s⁻¹ ∈ symmList V := by
  rcases Finset.mem_insert.mp hs with rfl|h
  · simp [symmList]
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_union.mp h with h|h
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv h)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp h)

namespace Layout

variable (W : Layout ρ L B C n) {V : Finset G}

def liftSites := W.U.image W.σ

theorem band_budget (V : Finset G) :
    ∃ b, ∀ a ∈ V, a ∈ W.D → a ∈ ambient ρ.ker L W.r b := by
  have aux (a : V) : ∃ b, a.val ∈ W.D → a.val ∈ ambient ρ.ker L W.r b := by
    by_cases h : a.val ∈ W.D
    · obtain ⟨k,hw⟩ := h
      exact ⟨k,fun _ => word_into_ambient _ _ hw⟩
    · exact ⟨0,fun e => (h e).elim⟩
  obtain ⟨b,h⟩ := Sys.Home.finite_bound (p := fun a : V => fun k =>
    a.val ∈ W.D → a.val ∈ ambient ρ.ker L W.r k) aux
    (fun _ _ _ h le e => ambient_mono _ _ le (h e))
  exact ⟨b,fun a ha => h ⟨a,ha⟩⟩

theorem close_moves (hV : ∀ a ∈ V, a ∈ W.D) :
    ∃ b, ∀ s ∈ B, ∀ w ∈ W.U, s*w ∈ W.U → ∀ a ∈ V, ∀ c ∈ V,
      c * W.σ (s*w) * (a*W.σ w)⁻¹ ∈ moves ρ.ker L (W.σ.middle B) W.r b := by
  let Z := W.liftSites * W.liftSites⁻¹ * (B.image W.σ)⁻¹
  obtain ⟨b,h⟩ := W.band_budget (V⁻¹ ∪ V*Z)
  refine ⟨b,?_⟩
  intro s hs w hw ht a ha c hc
  let d := W.σ (s*w) * (W.σ w)⁻¹ * (W.σ s)⁻¹
  have hd : d ∈ Z := Finset.mul_mem_mul (Finset.mul_mem_mul
      (Finset.mem_image_of_mem _ ht) (Finset.inv_mem_inv (Finset.mem_image_of_mem _ hw)))
    (Finset.inv_mem_inv (Finset.mem_image_of_mem _ hs))
  have he := h _ (Finset.mem_union_left _ (Finset.inv_mem_inv ha)) (W.D.inv_mem (hV a ha))
  have hf := h _ (Finset.mem_union_right _ (Finset.mul_mem_mul hc hd))
    (W.D.mul_mem (hV c hc) (W.defect hs hw ht))
  refine (moves_mem _ _ _).mpr ⟨_,_,_,he,hf,W.σ.mid hs,?_⟩
  simp [d,mul_assoc]

/-- The test set for the next rule is fixed before choosing its alphabet. -/
def Detect (V T : Finset G) (χ : Name G q → Fin W.p) :=
  ∀ K : Subgroup G, ∀ z, Valid K T z → ∀ s ∈ B, ∀ w ∈ W.U,
    s*w ∈ W.U → ∀ a ∈ V, ∀ c ∈ V,
    χ ((a*W.σ w) • z) = χ ((c*W.σ (s*w)) • z) → w⁻¹*(s*w) ∈ K.map ρ

theorem detection (hV : ∀ a ∈ V, a ∈ W.D) :
    ∃ T : Finset G, (∀ s ∈ T, s⁻¹ ∈ T) ∧ 1 ∈ T ∧
      ∀ q, ∃ χ : Name G q → Fin W.p, Reads G Name.see χ ∧ W.Detect V T χ := by
  obtain ⟨b,h⟩ := W.close_moves hV
  obtain ⟨E,hE,hχ⟩ := W.fits b
  let Z := moves ρ.ker L (W.σ.middle B) W.r b * E⁻¹
  refine ⟨symmList Z,inv_symmList Z,by simp [symmList],?_⟩
  intro q
  obtain ⟨χ,hr,hc⟩ := hχ (Name G q) (Fin q) Name.see {1}
  refine ⟨χ,hr,?_⟩
  intro K z hz s hs w hw ht a ha c hc' he
  let g := a*W.σ w
  let f := c*W.σ (s*w)
  have hm := h s hs w hw ht a ha c hc'
  have hu : (f*g⁻¹) • g • z = f • z := by simp [mul_smul]
  obtain ⟨e,he',hread⟩ := hc (g • z) _ hm (hu.symm ▸ he : χ (g • z) = χ ((f*g⁻¹) • g • z))
  have hv : z (e*g) = z f := by
    have rr := hread 1 (by simp)
    change Name.see (1 • (f*g⁻¹) • g • z) = _ at rr
    rw [hu,one_smul,one_smul,←mul_smul,Name.shift,Name.shift] at rr
    exact rr.symm
  have hin : f*g⁻¹*e⁻¹ ∈ symmList Z :=
    in_symmList (Finset.mul_mem_mul hm (Finset.inv_mem_inv he'))
  have hk : (e*g)⁻¹*f ∈ K := by
    have hx := hz.detect hin (e*g) (by simpa [mul_assoc] using hv)
    simpa [mul_assoc] using hx
  have h₁ : ρ a = 1 := band_le (hV a ha)
  have h₂ : ρ c = 1 := band_le (hV c hc')
  have h₃ : ρ e = 1 := hE e he'
  exact ⟨_,hk,by simp [f,g,W.σ.projects,h₁,h₂,h₃]⟩

end Layout

end SolvableHyperfinite.Charts
