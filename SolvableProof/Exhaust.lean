import SolvableProof.Orbit

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

universe u v
namespace Orbit

/-- A universe lift allows one to use countably many quotient coordinates
even when the group and the original action space have different universes. -/
theorem exhaust (Γ : Type u) (X : Type v) [Group Γ] [Countable Γ] [Group.IsSolvable Γ]
    [MulAction Γ X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul Γ X] :
    Exhaust Γ X := by
  let Y := ULift.{u} X
  letI : MulAction Γ Y := {
    smul g x := ULift.up (g • x.down)
    one_smul x := congrArg ULift.up (one_smul Γ x.down)
    mul_smul g h x := congrArg ULift.up (mul_smul g h x.down)
  }
  letI : MeasurableConstSMul Γ Y :=
    ⟨fun g => measurable_up.comp ((measurable_const_smul g).comp measurable_down)⟩
  obtain ⟨f,hf,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := X)
  let f' : Y → ℕ → Bool := fun y => f y.down
  have hf' : Measurable f' := hf.comp measurable_down
  have hi' : Function.Injective f' := fun _ _ he => congrArg ULift.up (hi he)
  letI : MeasurableEq Y := by
    constructor
    change BM fun p : Y × Y => p.1 = p.2
    exact (BM.eq (hf'.comp measurable_fst) (hf'.comp measurable_snd)).of_iff
      (fun _ => hi'.eq_iff)
  obtain ⟨n,hn⟩ := positive_length Γ
  have h := records.{u,v} n Γ Y (system Γ hf') hn
  obtain ⟨F,hF,hb,hc,hm,he⟩ := of_regular Γ hf' hi' h
  refine ⟨fun n x y => F n (ULift.up x) (ULift.up y),?_,?_,?_,?_,?_⟩
  · intro n
    exact ⟨fun _ => (hF n).refl _,fun a => (hF n).symm a,fun a b => (hF n).trans a b⟩
  · intro n
    exact (hb n).pull (measurable_up.comp measurable_fst) (measurable_up.comp measurable_snd)
  · intro n x
    apply ((hc n (ULift.up x)).image ULift.down).subset
    exact fun y hy => ⟨ULift.up y,hy,rfl⟩
  · exact fun n x y a => hm n _ _ a
  · intro x y
    rw [←he]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g,congrArg ULift.up hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨g,congrArg ULift.down hg⟩

end Orbit
end SolvableHyperfinite
