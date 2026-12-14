import SolvableProof.Sections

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

open PaletteScale Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

/-- Parameters fixed before the next finite test. The palette covers
every finite budget with the same number of colors. -/
structure Layout (ρ : G →* J) [IsMulCommutative ρ.ker] (L : ProperIntegerLength G)
    (B C : Finset J) (n : ℕ) where
  σ : Section ρ L
  p : ℕ
  r : ℕ
  m : ℕ
  room : n + 2*m + σ.top B ≤ r
  base : σ.top B ≤ m
  sites : ∀ w ∈ ball B (localRadius B.card p) * C, L.len (σ w) ≤ m
  fits : ∀ b, HasColor.{u,u,0} ρ.ker L (σ.middle B) r b p

theorem layout (hρ : Function.Surjective ρ) (L : ProperIntegerLength G)
    (B C : Finset J) (n : ℕ) : Nonempty (Layout ρ L B C n) := by
  obtain ⟨σ⟩ := Section.exists_of hρ L
  let S := σ.middle B
  let step := 1+2*S.sup L.len
  obtain ⟨K,_,hK⟩ := generators_card ρ.ker L
  let k := n + 2 * (σ.top B + σ.top C) + σ.top B
  let f (R : ℕ) := k * (R+1)
  let M (R : ℕ) := palette K step S.card (f R)
  let a := slope K step S.card
  have hM (R : ℕ) : M R ≤ tripleExp ((a*(k+1))*(R+1)) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [mul_assoc]
    change a * (k*(R+1)+1) ≤ a * _
    apply Nat.mul_le_mul_left
    rw [add_mul k 1,one_mul]
    omega
  obtain ⟨R,hR⟩ := exists_radius_for_triple_exp B.card (a*(k+1)) 0 M hM
  rw [zero_add] at hR
  let m := σ.top B * R + σ.top B + σ.top C
  refine ⟨σ,M R,f R,m,?_,?_,?_,?_⟩
  · unfold m f k
    simp only [mul_add,add_mul,mul_one,mul_assoc]
    omega
  · unfold m
    omega
  · intro w hw
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_mul.mp hw
    have h := σ.word (word_mono (fun _ he => he) hR ((mem_ball _ _ _).mp hb))
    exact (σ.mul _ _).trans (Nat.add_le_add (h.trans (Nat.le_add_right _ _)) (σ.le_top hc))
  · intro b
    apply hasColor_bounded _ _ _ (σ.midsymm B) K step _ _ hK
    · unfold step
      omega
    · intro s hs
      have h := Nat.mul_le_mul_left 2 (Finset.le_sup (f := L.len) hs)
      change 2 * L.len s ≤ 1 + 2 * S.sup L.len
      exact h.trans (Nat.le_add_left _ _)

namespace Layout

variable (W : Layout ρ L B C n)

def U := ball B (localRadius B.card W.p) * C

def D := band ρ.ker L W.r

theorem mem_U {w : J} (hw : w ∈ C) : w ∈ W.U :=
  Finset.mem_mul.mpr ⟨1,(mem_ball _ _ _).mpr (word_one _ _),w,hw,one_mul _⟩

theorem step {g : G} {v w : J} (h : Span ρ.ker L n g) (hv : v ∈ W.U)
    (hw : w ∈ W.U) (hk : v * ρ g = w) : W.σ v * g * (W.σ w)⁻¹ ∈ W.D :=
  W.σ.step h hk (W.sites v hv) (W.sites w hw) ((Nat.le_add_right _ _).trans W.room)

theorem defect {s w : J} (hs : s ∈ B) (hw : w ∈ W.U) (ht : s*w ∈ W.U) :
    W.σ (s*w) * (W.σ w)⁻¹ * (W.σ s)⁻¹ ∈ W.D := by
  apply band_mem
  · simp [MonoidHom.mem_ker,W.σ.projects,mul_assoc]
  have a := W.sites _ hw
  have b := W.sites _ ht
  have c := W.σ.le_top hs
  have d := L.len_mul (W.σ (s*w)) (W.σ w)⁻¹
  have e := L.len_mul (W.σ (s*w) * (W.σ w)⁻¹) (W.σ s)⁻¹
  rw [L.len_inv] at d e
  have f := W.room
  omega

end Layout

end SolvableHyperfinite.Charts
