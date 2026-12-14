import SolvableProof.Terminal
import Mathlib.GroupTheory.Solvable

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

abbrev Level (Γ : Type u) [Group Γ] (n : ℕ) := Γ ⧸ derivedSeries Γ n

def proj (Γ : Type u) [Group Γ] (n : ℕ) : Γ →* Level Γ n :=
  QuotientGroup.mk' (derivedSeries Γ n)

theorem onto (Γ : Type u) [Group Γ] (n : ℕ) : Function.Surjective (proj Γ n) :=
  QuotientGroup.mk'_surjective _

theorem proj_ker (Γ : Type u) [Group Γ] (n : ℕ) : (proj Γ n).ker = derivedSeries Γ n :=
  QuotientGroup.ker_mk' _

theorem by_ker (π : Γ →* J) (hφ : Function.Surjective φ) (h : φ.ker ≤ π.ker) :
    ∃ ρ : G →* J, ρ.comp φ = π := by
  let f (g : G) := π (hφ g).choose
  have e (x : Γ) : f (φ x) = π x := by
    apply inv_mul_eq_one.mp
    unfold f
    rw [←map_inv,←map_mul]
    apply h
    simp [MonoidHom.mem_ker,(hφ (φ x)).choose_spec]
  let ρ : G →* J := {
    toFun := f
    map_one' := by simpa using e 1
    map_mul' := by
      intro g a
      obtain ⟨x,rfl⟩ := hφ g
      obtain ⟨y,rfl⟩ := hφ a
      rw [←map_mul,e,e,e,map_mul]
  }
  exact ⟨ρ,MonoidHom.ext e⟩

theorem step_factor (hφ : Function.Surjective φ) (he : φ.ker = derivedSeries Γ (n+1)) :
    ∃ ρ : G →* Level Γ n, Function.Surjective ρ ∧ IsMulCommutative ρ.ker ∧
      ρ.comp φ = proj Γ n := by
  have hl : φ.ker ≤ (proj Γ n).ker := by
    rw [he,proj_ker]
    exact derivedSeries_antitone Γ (Nat.le_succ _)
  obtain ⟨ρ,e⟩ := by_ker _ hφ hl
  refine ⟨ρ,?_,?_,e⟩
  · intro w
    obtain ⟨x,rfl⟩ := onto Γ n w
    exact ⟨φ x, DFunLike.congr_fun e x⟩
  have hk : ρ.ker = (derivedSeries Γ n).map φ := by
    have h' := proj_ker Γ n
    rw [←e] at h'
    refine Eq.trans ?_ (congrArg (Subgroup.map φ) h')
    apply le_antisymm
    · intro g hg
      obtain ⟨x,rfl⟩ := hφ g
      exact ⟨x,hg,rfl⟩
    · rintro g ⟨x,hx,rfl⟩
      exact hx
  rw [hk,←Subgroup.commutator_self_eq_bot_iff,←Subgroup.map_commutator,
    ←derivedSeries_succ,←he]
  apply eq_bot_iff.mpr
  rintro g ⟨x,hx,rfl⟩
  exact Subgroup.mem_bot.mpr hx

theorem last_comm (h : derivedSeries Γ (n+1) = ⊥) :
    IsMulCommutative (derivedSeries Γ n) :=
  Subgroup.commutator_self_eq_bot_iff.mp h

theorem lower_level (Γ : Type u) [Group Γ] (n : ℕ) :
    derivedSeries (Level Γ n) n = ⊥ := by
  rw [←map_derivedSeries_eq (onto Γ n)]
  refine Eq.trans (congrArg (Subgroup.map (proj Γ n)) (proj_ker Γ n).symm) ?_
  apply eq_bot_iff.mpr
  rintro g ⟨x,hx,rfl⟩
  exact Subgroup.mem_bot.mpr hx

end SolvableHyperfinite
