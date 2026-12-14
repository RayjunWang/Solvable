import SolvableProof.Abelian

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

variable (e : R.Entries i) (k : ℕ)

/-- Put a constant full log off the invariant part under consideration.
This lets all quotient systems use exactly the same ambient space. -/
def filled : Log J (X × J) where
  L := C.L
  bit z t j := if R.Live e k z.1 then (R.log e k).bit z t j else true
  borel t j := Measurable.ite ((R.live_bm e k).pull measurable_fst)
    ((R.log e k).borel t j) measurable_const
  default := by
    intro z t h j
    by_cases a : R.Live e k z.1
    · rw [if_pos a] at h ⊢
      exact (R.log e k).default _ _ h _
    · simp [a] at h

theorem same_at (h : R.Live e k α.1) (s j : ℕ) :
    (R.filled e k).bit α s j = (R.log e k).bit α s j := if_pos h

theorem filled_on (h : R.Live e k α.1) (t : ℕ) :
    (R.filled e k).onAt α t ↔ (R.log e k).onAt α t := by
  rw [Log.onAt,R.same_at e k h]
  rfl

theorem filled_recurs (α : X × J) : (R.filled e k).Recurs α := by
  obtain ⟨x,u⟩ := α
  by_cases hx : R.Live e k x
  · have h : (R.log e k).Recurs (x,u) := by
      rw [←at_root x u]
      exact Log.Recurs.shift hx _
    intro m l a
    obtain ⟨b,hb,he⟩ := h m l a
    exact ⟨b,hb,fun t ht hl v hv =>
      (R.filled_on e k (α := v • (x,u)) hx t).mpr (he t ht hl v hv)⟩
  · intro m l a
    refine ⟨a,le_rfl,?_⟩
    intro t ht hl v hv
    change (if R.Live e k x then _ else true) = true
    rw [if_neg hx]

theorem reach_raw (h : R.Live e k α.1) (hr : (R.filled e k).Reach n α p) :
    (R.log e k).Reach n α p := by
  induction hr with
  | start ho =>
    refine .start ⟨ho.1,?_⟩
    intro s hs hl v hv
    exact (R.filled_on e k (α := v • α) h s).mp (ho.2 _ hs hl _ hv)
  | @renew u t _ ht hf ih =>
    obtain ⟨v,hv,he⟩ := hf
    exact .renew ih ht ⟨v,hv,(R.filled_on e k (α := v • α) h _).mp he⟩

theorem pass_fill (he : R.Live e k α.1 ↔ R.Live e k β.1)
    (hp : (R.log e k).Pass n α β) : (R.filled e k).Pass n α β := by
  intro h hr t ht v hv j hj
  by_cases ha : R.Live e k α.1
  · rw [R.same_at e k (α := v • α) ha,R.same_at e k (α := v • β) (he.mp ha)]
    exact hp h (R.reach_raw e k ha hr) t ht v hv j hj
  · have hb := mt he.mpr ha
    change (if R.Live e k α.1 then _ else true) = (if R.Live e k β.1 then _ else true)
    rw [if_neg ha,if_neg hb]

def quotient : Sys J (X × J) where
  toLog := R.filled e k
  toAmbient := product D J
  orbit _ _ := D.refl
  live := R.filled_recurs e k

theorem quotient_pair (h : D.E x y) : (R.quotient e k).E (x,1) (y,1) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨b,hb,hb'⟩ := R.forward e k hg
  have hv := (R.live_inv e k).iff hg.e
  exact ⟨π g,hg.ambient,b,hb,R.pass_fill e k hv.symm hb'.1,R.pass_fill e k hv hb'.2⟩

end Run

end Parallel
end SolvableHyperfinite
