import SolvableProof.Ready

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

variable [Countable G] [Countable J] [IsMulCommutative ρ.ker]
  {L : ProperIntegerLength G} {P R : I → Finset J} {c : I → ℕ}
  {C : Set Γ} {t : H.Tag m} {u : ℕ} [Finite I]

theorem child_ready
    (hc : ∀ i, Q.count i = 2*c i) (hp : Request (ρ.comp φ) Q C P)
    (hr : Keeps (ρ.comp φ) Q R)
    (Z : Focus c P R (marks (ρ.comp φ) Q)) (W : Layout ρ L Z.B Z.C n)
    (hspan : ∀ g ∈ C, Span ρ.ker L n (φ g))
    (hk : ∀ x, Q.dom x → t x = u → Returns ρ L n Z.C ((D.K x).map φ)) :
    ∃ B, (scale φ ρ.ker L).ok B ∧ ∃ d,
      Ready φ ((Q.refine H m C B t u).add d) := by
  let b := W.m + 2*(W.r+2*W.m)
  let B : Set Γ := {g | Span ρ.ker L b (φ g)}
  refine ⟨B,⟨b,fun _ h => h⟩,2*Grid.size W.D,Focus.childCounts c (Grid.size W.D),?_,?_⟩
  · rintro (_|i)
    · rfl
    · exact hc i
  intro P' hP'
  have hp' (i) (g) (hg : g ∈ P' (some i)) : ρ g ∈ P i ∧ Span ρ.ker L n g := by
    obtain ⟨a,ha,rfl⟩ := hP' _ _ hg
    exact ⟨(hp i _).mpr ⟨a,ha,rfl⟩,hspan _ ha.2⟩
  let Q' := (Q.refine H m C B t u).add (2*Grid.size W.D)
  have hs (K) (hK : K ∈ marks φ Q') :
      K.map ρ ∈ marks (ρ.comp φ) Q ∧ Returns ρ L n Z.C K := by
    obtain ⟨x,hx,rfl⟩ := hK
    exact ⟨⟨x,hx.1,(Subgroup.map_map _ _ _).symm⟩,hk x hx.1 hx.2⟩
  obtain ⟨V,Y,hV,hnext⟩ := Z.combine W hs hp'
  refine ⟨Z.childReps W V Y,?_,hnext⟩
  rintro (_|i) v hv w hw g e
  · trivial
  change v ∈ V * (R i).image W.σ at hv
  change w ∈ V * (R i).image W.σ at hw
  obtain ⟨a,ha,v',hv',rfl⟩ := Finset.mem_mul.mp hv
  obtain ⟨a',ha',w',hw',rfl⟩ := Finset.mem_mul.mp hw
  obtain ⟨v,hvv,rfl⟩ := Finset.mem_image.mp hv'
  obtain ⟨w,hww,rfl⟩ := Finset.mem_image.mp hw'
  obtain ⟨hb,he⟩ := cost_bound W (hV _ ha) (hV _ ha')
    (W.mem_U (Z.sub' (Z.sub (Z.mem i hvv)))) (W.mem_U (Z.sub' (Z.sub (Z.mem i hww))))
  refine ⟨hr i _ hvv _ hww g ?_,?_⟩
  · exact (congrArg ρ e).trans he
  · change Span ρ.ker L b (φ g)
    rw [e]
    exact hb

theorem descent (hQ : Ready (ρ.comp φ) Q) (hρ : Function.Surjective ρ)
    (hL : H.Lists Q.dom (ρ.comp φ)) (L : ProperIntegerLength G)
    (m : ℕ) (C : Set Γ) (hC : (scale φ ρ.ker L).ok C) :
    ∃ t : H.Tag m, ∀ u : ℕ, ∃ B, (scale φ ρ.ker L).ok B ∧ ∃ d,
      Ready φ ((Q.refine H m C B t u).add d) := by
  obtain ⟨P,hp,hP⟩ := request (Span.finite_image hC) Q
  obtain ⟨c,hc,h⟩ := hQ
  obtain ⟨R,hr,⟨b⟩⟩ := h P hP
  obtain ⟨Z⟩ := focus b
  obtain ⟨t,ht⟩ := hL.tag Q.bm m L Z.C
  obtain ⟨n,hn⟩ := hC
  refine ⟨t,fun u => ?_⟩
  obtain ⟨W⟩ := layout hρ L Z.B Z.C (n+u)
  apply child_ready hc hp hr Z W
  · exact fun _ hg => (hn _ hg).mono (Nat.le_add_right _ _)
  · exact fun x hx he => ht x hx _ (by omega)

end SolvableHyperfinite.Charts
