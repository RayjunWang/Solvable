import SolvableProof.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

variable {W : Layout ρ L B C n} {F S V Y T : Finset G}

/-- Prescribed short lifts on a finite window. -/
def Returns (ρ : G →* J) (L : ProperIntegerLength G) (n : ℕ) (C : Finset J) (K : Subgroup G) :=
  ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ K.map ρ → ∃ h ∈ K, ρ h = v⁻¹*w ∧ L.len h ≤ n

namespace Station

variable (a : Station W F S V Y T q) {x y : Name G q} {w v : J} {g : G} {K : Subgroup G}

theorem agree (hx : a.clear x) (hy : a.clear y)
    (hw : w ∈ W.U) (hv : v ∈ W.U) (hk : v*ρ g = w)
    (hg : g ∈ F ∧ Span ρ.ker L n g ∨ L.len g ≤ n) (he : g • x = y) :
    a.obs x w = a.obs y v := by
  have r : (W.σ v * g * (W.σ w)⁻¹) • W.σ w • x = W.σ v • y := by simp [mul_smul,he]
  have h := a.rule.agree (W.σ w • x) _ (W.in_horiz hv hw hk hg) (hx _ hw)
  rw [r] at h
  simpa only [obs,rep,mul_smul] using h (hy _ hv)

theorem same (hx : a.clear x) (hz : Valid K T x)
    (hr : Returns ρ L n C K) (hw : w ∈ C) (hv : v ∈ C) (hk : v⁻¹*w ∈ K.map ρ) :
    a.obs x w = a.obs x v ∧ a.reduced x w = a.reduced x v := by
  obtain ⟨g,hg,he,hl⟩ := hr v hv w hw hk
  constructor
  · exact a.agree hx hx (W.mem_U hw) (W.mem_U hv) (by simp [he]) (Or.inr hl) (hz.fixes hg)
  apply layerNormalize_agree
  intro t ht
  have h := a.agree hx hx (Finset.mul_mem_mul ht hw) (Finset.mul_mem_mul ht hv)
    (by simp [he,mul_assoc]) (Or.inr hl) (hz.fixes hg)
  exact congrArg Prod.fst h

theorem shifted (hx : a.clear x) (hy : a.clear (g • x))
    (hg : g ∈ F ∧ Span ρ.ker L n g) (hv : v ∈ C) (hk : v*ρ g ∈ C) :
    a.obs x (v*ρ g) = a.obs (g • x) v ∧ a.reduced x (v*ρ g) = a.reduced (g • x) v := by
  constructor
  · exact a.agree hx hy (W.mem_U hk) (W.mem_U hv) rfl (Or.inl hg) rfl
  apply layerNormalize_agree
  intro t ht
  have h := a.agree hx hy (Finset.mul_mem_mul ht hk) (Finset.mul_mem_mul ht hv)
    (mul_assoc _ _ _) (Or.inl hg) rfl
  exact congrArg Prod.fst h

theorem realizes [Countable J] (hi : ∀ s ∈ B, s⁻¹ ∈ B)
    (hx : a.clear x) (hz : Valid K T x) (hr : Returns ρ L n C K)
    {H : Finset J} (hH : H ⊆ C) (hB : B*H ⊆ C) :
    ∃ z, Valid (K.map ρ) B z ∧ ∀ v ∈ H, z v = a.reduced x v := by
  apply extend_one _ hi le_rfl H C hH hB
  · intro v hv w hw e
    exact (a.same hx hz hr hw hv e).2.symm
  intro s hs v hv he
  have hw := hH hv
  have ht := hB (Finset.mul_mem_mul hs hv)
  have h : a.raw x v = a.raw x (s*v) :=
    by_contra (fun hne => layer_ne B hi hs hne he)
  exact a.det K x hz s hs v (W.mem_U hw) (W.mem_U ht) _ (a.rule.mem _) _ (a.rule.mem _) h

theorem letter {x y : Name G q} {w v : J} (e : a.obs x w = a.obs y v) :
    x (a.rep x w) = y (a.rep y v) := by
  have h : Name.see (a.rep x w • x) = Name.see (a.rep y v • y) := congrArg Prod.snd e
  simpa using h

end Station

end SolvableHyperfinite.Charts
