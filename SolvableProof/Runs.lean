import SolvableProof.Days

set_option autoImplicit false
set_option maxHeartbeats 1450000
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

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

def start (n : ℕ) := (R.day (n^2)).m

theorem charge (hp : p+1 ∈ dates n) :
    indexCost C n (R.start n) ≤ request C p (R.day p).m := by
  have h := date_gt hp
  have ht := (date_in _ _).mp hp
  exact request_le (by omega) (R.mono (show n^2 ≤ p by omega))

theorem enough (hp : p+1 ∈ dates n) :
    indexCost C n (R.start n) + (R.day (p+1)).d ≤ R.start (n+1) := by
  have h := (R.step p).cost
  have a := R.charge hp
  have b : (R.day (p+1)).m ≤ R.start (n+1) := R.mono ((date_in _ _).mp hp).2
  omega

theorem pool_bound (h : (R.pool n).test x y) :
    ∃ b, D.U b x y ∧ indexCost C n (R.start n) + b ≤ R.start (n+1) := by
  rcases R.pool_sub h with rfl|⟨p,hp,e⟩
  · have ht : n^2+1 ∈ dates n := (date_in _ _).mpr
      ⟨Nat.lt_succ_self _,Nat.succ_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))⟩
    exact ⟨_,U.refl _ _ _,R.enough ht⟩
  · cases p with
    | zero => exact (Nat.not_lt_zero _ (date_gt hp)).elim
    | succ p => exact ⟨_,(R.step p).bound e,R.enough hp⟩

theorem control (n : ℕ) : (Home.trivial D).Controls (R.pool n).test := by
  apply ((Home.trivial D).controls_ball (R.start (n+1))).sub
  intro x y h
  obtain ⟨b,hb,hl⟩ := R.pool_bound h
  exact ⟨hb.mono (by omega),hb.ambient⟩

theorem combined (h : (Home.trivial D).cap R.pool n ≤ (Home.trivial D).ball (R.start n)) :
    ((Home.trivial D).ball n).sum ((Home.trivial D).cap R.pool n) ≤
      (Home.trivial D).ball (n + R.start n) :=
  Test.sum_le ((Home.trivial D).up (Nat.le_add_right _ _))
    (le_trans h ((Home.trivial D).up (Nat.le_add_left _ _)))

theorem cap_bound (n : ℕ) :
    (Home.trivial D).cap R.pool n ≤ (Home.trivial D).ball (R.start n) := by
  let H := Home.trivial D
  induction n with
  | zero =>
    intro x y h
    have he : x = y := h
    subst y
    exact (H.ball _).self _
  | succ n ih =>
    intro x y h
    rw [Home.cap] at h
    obtain ⟨v,w,hx,hv,hy⟩ := h
    have ha := (H.along (Test.path_map hx (R.combined ih))).1
    have hc := (H.along (Test.path_map hy (R.combined ih))).1
    obtain ⟨b,hb,hl⟩ := R.pool_bound hv
    have h' := (ha.join hb).join hc
    refine ⟨h'.mono (le_trans ?_ hl),h'.ambient⟩
    unfold indexCost
    rw [show 4*total C (n+1)+4 = 2*(2*total C (n+1)+2) by omega,mul_assoc]
    omega

theorem apart (n : ℕ) : (R.pool n).Apart ((Home.trivial D).target R.pool n).rel := by
  intro j x y hx hy e
  have h : D.U (indexCost C n (R.start n)) x y :=
    ((Home.trivial D).along (Test.path_map e (R.combined (R.cap_bound n)))).1
  suffices aux : ∀ p ∈ dates n, (R.day p).F.Apart (D.U (indexCost C n (R.start n))) by
    let d := (enumerate C n).symm j
    exact aux _ d.1.property d.2 hx hy h
  rintro (_|p) hp j x y hx hy h
  · exact (Nat.not_lt_zero _ (date_gt hp)).elim
  · exact (R.step p).sep j hx hy (h.mono (R.charge hp))

def Rich (x : X) := ∀ a : ℕ, ∃ n ≥ a, ∀ p ∈ dates n, ∃ i, (R.day p).E.Full p i x

theorem rare : D.Small (fun x => ¬ R.Rich x) := by
  apply (Home.trivial D).divide_control R.pool R.control R.apart
  intro x hx y e
  unfold Rich at hx
  push Not at hx
  obtain ⟨a,ha⟩ := hx
  obtain ⟨k,hk⟩ := e.cost
  refine ⟨a+k,?_⟩
  intro n hn
  obtain ⟨p,hp,h⟩ := ha n (by omega)
  have hl := date_gt hp
  cases p with
  | zero => omega
  | succ p => exact R.pool_dom hp ((R.step p).cover h (hk.mono (by omega)))

end Run

end Parallel
end SolvableHyperfinite
