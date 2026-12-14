import SolvableProof.Induction

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite

universe u v
namespace Orbit

variable {Γ : Type u} {X : Type v} [Group Γ] [Countable Γ] [MulAction Γ X]
  [MeasurableSpace X] [MeasurableConstSMul Γ X]

def ambient (Γ X : Type*) [Group Γ] [Countable Γ] [MulAction Γ X]
    [MeasurableSpace X] [MeasurableConstSMul Γ X] : Ambient X :=
  Ambient.ofMap (fun x y => ∃ g : Γ, g • x = y)
    ⟨fun x => ⟨1,one_smul _ _⟩,by
      rintro x _ ⟨g,rfl⟩
      exact ⟨g⁻¹,inv_smul_smul _ _⟩,by
      rintro x _ _ ⟨g,rfl⟩ ⟨f,rfl⟩
      exact ⟨f*g,mul_smul _ _ _⟩⟩
    (fun g : Γ => fun x => g • x) (fun _ => measurable_const_smul _) (fun _ _ => Iff.rfl)

variable (Γ) {f : X → ℕ → Bool}

def system (hf : Measurable f) : Sys Γ X where
  toAmbient := ambient Γ X
  orbit g _ := ⟨g,rfl⟩
  toLog := {
    L := ProperIntegerLength.ofCountable Γ
    bit x _
      | 0 => true
      | n+1 => f x n
    borel := by
      rintro _ (_|n)
      · exact measurable_const
      · exact (measurable_pi_apply n).comp hf
    default := fun _ _ hn => (hn rfl).elim
  }
  live := fun _ _ _ a => ⟨a,le_rfl,fun _ _ _ _ _ => rfl⟩

theorem exact_at (hf : Measurable f) (hi : Function.Injective f)
    {x y : X} {N : ℕ} (h : (system Γ hf).P N x y) : x = y := by
  let D := system Γ hf
  apply hi
  funext n
  let a := 2*N+n+1
  have ho : D.Opening N x a := ⟨by unfold a; omega,fun _ _ _ _ _ => rfl⟩
  have he := h.1 a (.start ho) (a+1) (Nat.lt_succ_self _) 1
    (by rw [D.L.len_one,mul_zero]; exact Nat.zero_le _) (n+1) (by unfold a; omega)
  rw [one_smul,one_smul] at he
  exact he

theorem positive_length [Group.IsSolvable Γ] : ∃ n, derivedSeries Γ (n+1) = ⊥ := by
  obtain ⟨n,h⟩ := Group.IsSolvable.solvable (G := Γ)
  exact ⟨n,eq_bot_iff.mpr ((derivedSeries_antitone Γ (Nat.le_succ n)).trans (le_of_eq h))⟩

def Exhaust (Γ X : Type*) [Group Γ] [MulAction Γ X] [MeasurableSpace X] :=
  ∃ F : ℕ → X → X → Prop, (∀ n, Equivalence (F n)) ∧ (∀ n, BR (F n)) ∧
    (∀ n x, {y | F n x y}.Finite) ∧ (∀ n x y, F n x y → F (n+1) x y) ∧
    ∀ x y, (MulAction.orbitRel Γ X).r x y ↔ ∃ n, F n x y

theorem of_regular [MeasurableEq X] (hf : Measurable f) (hi : Function.Injective f)
    (h : (system Γ hf).Regular) : Exhaust Γ X := by
  let D := system Γ hf
  obtain ⟨F,hF⟩ := h
  refine ⟨fun n => (F.row n).rel,fun n => (F.row n).equiv,fun n => (F.row n).br,?_,
    fun n _ _ e => F.mono (Nat.le_succ n) e,?_⟩
  · intro n x
    apply ((D.L.finite_ball n).image (fun g => g • x)).subset
    intro y hy
    obtain ⟨g,hg⟩ := F.bound hy
    exact ⟨g,hg.len,(exact_at Γ hf hi hg.front.pass).symm⟩
  · intro x y
    constructor
    · rintro ⟨g,rfl⟩
      exact hF _ trivial _ (D.action g y 0).goes.rev.e
    · rintro ⟨n,hn⟩
      exact (F.row n).ambient ((F.row n).rev hn)

end Orbit
end SolvableHyperfinite
