import SolvableProof.Bounds
import SolvableProof.Home
import Mathlib.Algebra.Group.Pointwise.Set.Finite

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open scoped Pointwise
variable {G X : Type*} [Group G]

structure Scale (G : Type*) [Group G] where
  ok : Set G → Prop
  finite : ∀ ⦃S⦄, Set.Finite S → ok S
  sub : ∀ ⦃S T⦄, S ⊆ T → ok T → ok S
  union : ∀ ⦃S T⦄, ok S → ok T → ok (S ∪ T)
  mul : ∀ ⦃S T⦄, ok S → ok T → ok (S*T)

namespace Scale

def bottom (G : Type*) [Group G] : Scale G where
  ok := Set.Finite
  finite _ h := h
  sub _ _ h k := k.subset h
  union _ _ h k := h.union k
  mul _ _ h k := h.mul k

theorem unions (B : Scale G) {I : Type*} [Finite I] {S : I → Set G}
    (h : ∀ i, B.ok (S i)) : B.ok (⋃ i, S i) := by
  letI := Fintype.ofFinite I
  suffices aux : ∀ t : Finset I, B.ok (⋃ i ∈ t, S i) by simpa using aux Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using B.finite Set.finite_empty
  | @insert i t hi ih => simpa using B.union (h i) ih

theorem power (B : Scale G) {S : Set G} (h : B.ok S) (n : ℕ) : B.ok (S^n) := by
  induction n with
  | zero => rw [pow_zero]; exact B.finite (Set.finite_singleton _)
  | succ n ih => rw [pow_succ]; exact B.mul ih h

end Scale

abbrev Trace (G X : Type*) := X → G → X → Prop

/-- A path labelled by the product of its chosen witnesses. -/
inductive Walk (P : Trace G X) : ℕ → X → G → X → Prop
  | nil (x : X) : Walk P 0 x 1 x
  | more {k : ℕ} {x y z : X} {f g : G} (prior : Walk P k x f y)
      (last : P y g z) : Walk P (k+1) x (g*f) z

namespace Walk

variable {P Q : Trace G X} {x y z : X} {f g : G} {n m : ℕ}

theorem labels (h : Walk P n x g y) {B : Set G}
    (ha : ∀ ⦃x a y⦄, P x a y → a ∈ B) : g ∈ B^n := by
  induction h with
  | nil => simp
  | more _ e ih => rw [pow_succ']; exact Set.mul_mem_mul (ha e) ih

theorem change (h : Walk P n x g y)
    (ht : ∀ ⦃k f u a v⦄, k < n → Walk P k x f u → P u a v → Q u a v) :
    Walk Q n x g y := by
  induction h with
  | nil => exact .nil _
  | more h e ih =>
    exact .more (ih fun _ _ _ _ _ hk => ht (by omega)) (ht (by omega) h e)

theorem map (h : Walk P n x g y) (ht : ∀ ⦃x a y⦄, P x a y → Q x a y) :
    Walk Q n x g y := h.change fun _ _ _ _ _ _ _ => fun h => ht h

theorem inside [MeasurableSpace X] {A : Ambient X} {R : Part A}
    (h : Walk P n x g y) (ht : ∀ ⦃x a y⦄, P x a y → R x y) : R x y := by
  induction h with
  | nil => exact R.refl _
  | more _ e ih => exact R.join ih (ht e)

theorem path [MeasurableSpace X] {A : Ambient X} {T : Test A}
    (h : Walk P n x g y) (ht : ∀ ⦃x a y⦄, P x a y → T x y) : T.path n x y := by
  induction h with
  | nil => rfl
  | more _ e ih => exact Test.path_add ih (Test.step (ht e))

theorem lift [MeasurableSpace X] {A : Ambient X} {T : Test A}
    (h : T.path n x y) (ht : ∀ ⦃x y⦄, T x y → ∃ a, P x a y) :
    ∃ g, Walk P n x g y := by
  induction n generalizing y with
  | zero => rw [Test.path_zero h]; exact ⟨_,.nil _⟩
  | succ n ih =>
    obtain ⟨z,a,b⟩ := Test.path_split (m := n) (n := 1) h
    obtain ⟨u,hu,hv⟩ := b
    rw [Test.path_zero hv] at hu
    obtain ⟨_,hw⟩ := ih a
    obtain ⟨_,he⟩ := ht hu
    exact ⟨_,.more hw he⟩

variable [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

theorem cost (D : Sys G X) (B : Set G) (hb : B.Finite) (n m : ℕ) :
    ∃ L, ∀ ⦃P : Trace G X⦄, (∀ ⦃x a y⦄, P x a y → a ∈ B ∧ D.Move m x a y) →
      ∀ ⦃x g y⦄, Walk P n x g y → D.Move L x g y := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro P h x g y hh
    cases hh
    exact .refl _ _ _
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨2*max m (2*L+hb.toFinset.sup D.L.len),?_⟩
    intro P h x g y hh
    cases hh with
    | @more _ _ _ _ f g k e =>
      have hv := Finset.le_sup (f := D.L.len) (hb.mem_toFinset.mpr (h e).1)
      exact ((hL h k).join (h e).2).mono (by omega)

end Walk
end SolvableHyperfinite
