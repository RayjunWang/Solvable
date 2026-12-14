import SolvableProof.Live

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

def pull (D : Sys Γ X) (P : Part (product D J)) : Part D.toAmbient where
  rel x y := P (x,1) (y,1)
  br := P.br.pull (measurable_fst.prodMk measurable_const) (measurable_snd.prodMk measurable_const)
  ambient _ _ h := P.ambient h
  equiv := ⟨fun _ => P.refl _,fun h => P.rev h,fun h k => P.join h k⟩

namespace Run

variable (R : Run C)

def Frequent (i : Bool) (x : X) := ∀ a : ℕ, ∃ p ≥ a, R.bit i p (x,1)

theorem freq (h : R.Rich x) : ∃ i, R.Frequent i x := by
  apply Home.finite_frequent (P := fun i p => R.bit i p (x,1))
  intro m
  obtain ⟨n,hn,he⟩ := h m
  have hp : n^2+1 ∈ dates n := (date_in _ _).mpr
    ⟨Nat.lt_succ_self _,Nat.succ_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))⟩
  obtain ⟨i,hi⟩ := he _ hp
  exact ⟨_,hn.trans (date_gt hp).le,i,hi _ (C.root _)⟩

theorem freq_small (hπ : ∀ g, π g = 1) (i : Bool) : D.Small (R.Frequent i) := by
  apply small_uniform (fun p => pull D (R.W i p))
  · exact fun _ _ h _ _ e => R.nest i h e
  · exact fun p => ⟨_,fun _ _ h => (R.day p).B.size i h⟩
  rintro x hx y ⟨g,hg⟩
  obtain ⟨n,hn⟩ := hg.cost
  obtain ⟨p,hp,h⟩ := hx (n+1)
  have he := R.lifted (i := i) (u := 1) (by omega : 0 < p) (hn.mono (by omega))
    (C.root p) (by rw [hπ,one_mul]; exact C.root p) (Or.inl ⟨1,h⟩)
  rw [hπ,one_mul] at he
  exact ⟨p,he⟩

include R in
theorem collapse (hπ : ∀ g, π g = 1) : D.Regular := by
  apply R.rare.cover (Small.count (R.freq_small hπ))
  exact fun x => or_iff_not_imp_left.mpr (fun h => R.freq (not_not.mp h))

end Run

theorem base (D : Sys Γ X) (hΓ : derivedSeries Γ 1 = ⊥) : D.Regular := by
  letI : Countable (Level Γ 0) := (onto Γ _).countable
  letI : MeasurableSpace (Level Γ 0) := ⊤
  letI : MeasurableSingletonClass (Level Γ 0) := ⟨fun _ => trivial⟩
  letI : IsMulCommutative (proj Γ 0).ker := by rw [proj_ker]; exact last_comm hΓ
  obtain ⟨C⟩ := configure D (onto Γ 0)
  obtain ⟨R⟩ := run C
  apply R.collapse
  intro g
  apply MonoidHom.mem_ker.mp
  rw [proj_ker,derivedSeries_zero]
  trivial

end Parallel
end SolvableHyperfinite
