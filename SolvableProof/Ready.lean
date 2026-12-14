import SolvableProof.Returns
import SolvableProof.Merger

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

def marks (π : Γ →* J) (Q : Job D I) : Set (Subgroup J) :=
  {K | ∃ x, Q.dom x ∧ (D.K x).map π = K}

def Permitted (π : Γ →* J) (Q : Job D I) (P : I → Finset J) :=
  ∀ i, ∀ k ∈ P i, ∃ g ∈ Q.allow i, π g = k

def Keeps (π : Γ →* J) (Q : Job D I) (R : I → Finset J) :=
  ∀ i, ∀ v ∈ R i, ∀ w ∈ R i, ∀ g, π g = w⁻¹*v → g ∈ Q.keep i

def Ready (π : Γ →* J) (Q : Job D I) :=
  ∃ c : I → ℕ, (∀ i, Q.count i = 2*c i) ∧
    ∀ P, Permitted π Q P → ∃ R, Keeps π Q R ∧ Nonempty (Chart c P R (marks π Q))

def Request (π : Γ →* J) (Q : Job D I) (C : Set Γ) (P : I → Finset J) :=
  ∀ i k, k ∈ P i ↔ ∃ g ∈ Q.allow i ∩ C, π g = k

theorem request {C : Set Γ} (hc : (π '' C).Finite) (Q : Job D I) :
    ∃ P, Request π Q C P ∧ Permitted π Q P := by
  have h (i) : (π '' (Q.allow i ∩ C)).Finite := hc.subset (Set.image_mono Set.inter_subset_right)
  refine ⟨fun i => (h i).toFinset,fun i _ => (h i).mem_toFinset,?_⟩
  intro i k hk
  obtain ⟨g,hg,e⟩ := (h i).mem_toFinset.mp hk
  exact ⟨g,hg.1,e⟩

theorem first_ready (D : Sys Γ X) {V : X → Prop} (hv : BM V)
    (he : ∀ g, π g = 1) : Ready π (root D hv 2) := by
  refine ⟨fun _ => 1,fun _ => rfl,fun P hp => ⟨fun _ => {1},
    fun _ _ _ _ _ _ _ => Set.mem_univ _,?_⟩⟩
  refine ⟨{1},by simp,by simp,?_⟩
  intro q _
  let j : Piece J q := ⟨fun _ => True,fun _ => 1,reads_const _ _ _,reads_const _ _ _⟩
  refine ⟨fun _ _ => j,fun _ => ⟨(),0,trivial⟩,fun _ _ _ _ => Finset.mem_singleton_self 1,?_⟩
  intro i _ _ _ z _ k _ _ hk
  obtain ⟨g,_,rfl⟩ := hp i k hk
  rw [he,mul_one]

variable [Countable G] [Countable J] [IsMulCommutative ρ.ker]
  {L : ProperIntegerLength G} {P R : I → Finset J} {c : I → ℕ}
  {M : Set (Subgroup J)} {C : Set Γ} {t : H.Tag m} {u : ℕ}

theorem cost_bound {B C : Finset J} (W : Layout ρ L B C n)
    {a b : G} {v w : J} (ha : a ∈ W.D) (hb : b ∈ W.D) (hv : v ∈ W.U) (hw : w ∈ W.U) :
    Span ρ.ker L (W.m + 2*(W.r+2*W.m)) ((b*W.σ w)⁻¹*(a*W.σ v)) ∧
    ρ ((b*W.σ w)⁻¹*(a*W.σ v)) = w⁻¹*v := by
  have h₁ : ρ a = 1 := band_le ha
  have h₂ : ρ b = 1 := band_le hb
  refine ⟨?_,by simp [W.σ.projects,h₁,h₂]⟩
  have h : L.len (W.σ w)⁻¹ ≤ W.m := by rw [L.len_inv]; exact W.sites _ hw
  have e := ((Span.short (A := ρ.ker) h).mul
    (Span.horiz (W.D.mul_mem (W.D.inv_mem hb) ha))).mul
    (Span.short (A := ρ.ker) (W.sites _ hv))
  simpa only [mul_inv_rev,mul_assoc] using e

end SolvableHyperfinite.Charts
