import SolvableProof.Bands

set_option autoImplicit false
set_option maxHeartbeats 1200000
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

/-- A shortest section of a quotient map. -/
structure Section (ρ : G →* J) (L : ProperIntegerLength G) where
  pick : J → G
  projects : ∀ w, ρ (pick w) = w
  short : ∀ g, L.len (pick (ρ g)) ≤ L.len g

namespace Section

instance : CoeFun (Section ρ L) (fun _ => J → G) := ⟨pick⟩

theorem exists_of (hρ : Function.Surjective ρ) (L : ProperIntegerLength G) :
    Nonempty (Section ρ L) := by
  have h (w : J) : ∃ n, ∃ g, ρ g = w ∧ L.len g = n := by
    obtain ⟨g,rfl⟩ := hρ w
    exact ⟨_,g,rfl,rfl⟩
  choose f hf using fun w => Nat.find_spec (h w)
  refine ⟨f,fun w => (hf w).1,fun g => ?_⟩
  rw [(hf _).2]
  exact Nat.find_min' (h (ρ g)) ⟨_,rfl,rfl⟩

variable (σ : Section ρ L) {B C : Finset J} {w v : J}

theorem mul (v w : J) : L.len (σ (v*w)) ≤ L.len (σ v) + L.len (σ w) := by
  have h := σ.short (σ v * σ w)
  rw [map_mul,σ.projects,σ.projects] at h
  exact h.trans (L.len_mul _ _)

def top (C : Finset J) := C.sup (fun w => L.len (σ w))

theorem le_top (hw : w ∈ C) : L.len (σ w) ≤ σ.top C :=
  Finset.le_sup (f := fun a => L.len (σ a)) hw

theorem word (hw : IsWord B r w) : L.len (σ w) ≤ σ.top B * r := by
  obtain ⟨t,ht,hB,rfl⟩ := hw
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  clear ht
  induction t with
  | nil =>
    have h := σ.short 1
    simpa [L.len_one] using h
  | cons a t ih =>
    have h := σ.le_top (hB a List.mem_cons_self)
    have h' := ih (fun b hb => hB b (List.mem_cons_of_mem a hb))
    rw [List.length_cons,List.prod_cons,mul_add,mul_one,add_comm]
    exact (σ.mul _ _).trans (Nat.add_le_add h h')

theorem step {g : G} (h : Span ρ.ker L n g) (hk : v * ρ g = w)
    (hv : L.len (σ v) ≤ m) (hw : L.len (σ w) ≤ m) (hr : n + 2*m ≤ r) :
    σ v * g * (σ w)⁻¹ ∈ band ρ.ker L r := by
  obtain ⟨a,ha,f,hf,rfl⟩ := h
  have hh : ρ a = 1 := band_le ha
  rw [map_mul,hh,one_mul] at hk
  have h₁ : σ v * a * (σ v)⁻¹ ∈ band ρ.ker L r := band_conj ha (by omega)
  have h₂ : σ v * f * (σ w)⁻¹ ∈ band ρ.ker L r := by
    apply band_mem
    · simp [MonoidHom.mem_ker,σ.projects,hk]
    · have b := L.len_mul (σ v) f
      have c := L.len_mul (σ v*f) (σ w)⁻¹
      rw [L.len_inv] at c
      omega
  simpa only [mul_assoc,inv_mul_cancel_left] using (band _ _ _).mul_mem h₁ h₂

def middle (B : Finset J) := B.image σ ∪ (B.image σ)⁻¹

theorem mid {s : J} (hs : s ∈ B) : σ s ∈ σ.middle B :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)

theorem midsymm (B : Finset J) (a : G) (ha : a ∈ σ.middle B) : a⁻¹ ∈ σ.middle B := by
  rcases Finset.mem_union.mp ha with h|h
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv h)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp h)

end Section

end SolvableHyperfinite.Charts
