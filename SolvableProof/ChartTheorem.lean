import SolvableProof.Series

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

def Strategy (H : Home D) (V : X → Prop) (π : Γ →* J) :=
  ∃ ss : List (Scale Γ), ∀ {I : Type} [Finite I] (Q : Job D I),
    (∀ x, Q.dom x → V x) → Ready π Q → Plays H ss Q

theorem strategy_end (h : H.Heights V) : Strategy H V (MonoidHom.id Γ) := by
  refine ⟨[],?_⟩
  intro I _ Q hv hQ
  apply terminal hQ
  intro g m x
  obtain ⟨b,hb⟩ := h g m x
  exact ⟨b,fun y e hy => hb y e (hv y hy)⟩

theorem strategy_step [Countable G] [Countable J] [IsMulCommutative ρ.ker]
    (hρ : Function.Surjective ρ) (he : ρ.comp φ = π)
    (h : H.Lists V π) (hp : Strategy H V φ) : Strategy H V π := by
  subst π
  obtain ⟨ss,hs⟩ := hp
  let L := ProperIntegerLength.ofCountable G
  refine ⟨scale φ ρ.ker L :: ss,?_⟩
  intro I _ Q hv hQ
  have h' : H.Lists Q.dom (ρ.comp φ) := by
    intro u m x
    obtain ⟨F,hF⟩ := h u m x
    exact ⟨F,fun y e hy => hF y e (hv y hy)⟩
  intro m C hC
  obtain ⟨t,ht⟩ := descent hQ hρ h' L m C hC
  refine ⟨t,fun u => ?_⟩
  obtain ⟨B,hB,d,hd⟩ := ht u
  exact ⟨B,hB,d,hs _ (fun x hx => hv x hx.1) hd⟩

theorem strategy_derived [Countable G] (hφ : Function.Surjective φ)
    (he : φ.ker = derivedSeries Γ (m+1))
    (h : H.Lists V (proj Γ m)) (hp : Strategy H V φ) :
    Strategy H V (proj Γ m) := by
  letI : Countable (Level Γ m) := (onto Γ m).countable
  obtain ⟨ρ,hρ,ha,e⟩ := step_factor hφ he
  exact strategy_step hρ e h hp

/-- The finite-list criterion for a regular exhaustion of the record relation. -/
theorem criterion (hΓ : derivedSeries Γ (n+1) = ⊥)
    (hv : BM V) (hi : D.Inv V) (hh : H.Heights V)
    (hl : ∀ m, m ≤ n → H.Lists V (proj Γ m)) : D.Small V := by
  have st (k : ℕ) (hk : k ≤ n) : Strategy H V (proj Γ (n-k)) := by
    induction k with
    | zero =>
      rw [Nat.sub_zero]
      apply strategy_derived (φ := MonoidHom.id Γ) Function.surjective_id _ (hl _ le_rfl)
        (strategy_end hh)
      rw [hΓ]
      ext g
      simp
    | succ k ih =>
      let j := n-(k+1)
      letI : Countable (Level Γ (j+1)) := (onto Γ _).countable
      have h := ih (by omega)
      rw [show n-k = j+1 by unfold j; omega] at h
      exact strategy_derived (onto Γ (j+1)) (proj_ker Γ _) (hl j (by unfold j; omega)) h
  have h := st n le_rfl
  rw [Nat.sub_self] at h
  obtain ⟨ss,hs⟩ := h
  have he (g : Γ) : proj Γ 0 g = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [proj_ker,derivedSeries_zero]
    trivial
  exact merge hv hi (hs _ (fun _ h => h) (first_ready D hv he))

end SolvableHyperfinite.Charts
