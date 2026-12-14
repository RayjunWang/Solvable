import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace SolvableHyperfinite

open Set Filter
open scoped Classical

variable {X Y Z U I J : Type*} [MeasurableSpace X]

/-- Convenient predicate notation for countable Boolean operations. -/
abbrev BM (p : X → Prop) : Prop := MeasurableSet {x | p x}

namespace BM

variable {p q : X → Prop}

theorem const (P : Prop) : BM (fun _ : X => P) := MeasurableSet.const _

theorem neg (h : BM p) : BM (fun x => ¬ p x) := h.compl

theorem conj (h : BM p) (h' : BM q) : BM (fun x => p x ∧ q x) := h.inter h'

theorem disj (h : BM p) (h' : BM q) : BM (fun x => p x ∨ q x) := h.union h'

theorem imp (h : BM p) (h' : BM q) : BM (fun x => p x → q x) := by
  simpa only [imp_iff_not_or] using h.neg.disj h'

theorem iff (h : BM p) (h' : BM q) : BM (fun x => p x ↔ q x) := by
  simpa only [iff_iff_implies_and_implies] using (h.imp h').conj (h'.imp h)

theorem of_iff (h : BM p) (e : ∀ x, p x ↔ q x) : BM q := by
  have h' : p = q := funext (fun x => propext (e x))
  rwa [← h']

theorem all [Countable I] {r : X → I → Prop}
    (hr : ∀ i, BM (fun x => r x i)) : BM (fun x => ∀ i, r x i) := by
  change MeasurableSet {x | ∀ i, r x i}
  rw [ofPred_forall]
  exact MeasurableSet.iInter hr

theorem ex [Countable I] {r : X → I → Prop}
    (hr : ∀ i, BM (fun x => r x i)) : BM (fun x => ∃ i, r x i) := by
  change MeasurableSet {x | ∃ i, r x i}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion hr

theorem eventually {r : X → ℕ → Prop}
    (hr : ∀ i, BM (fun x => r x i)) : BM (fun x => ∀ᶠ n in atTop, r x n) := by
  simp only [eventually_atTop]
  exact BM.ex fun _ => BM.all fun j => (BM.const _).imp (hr j)

theorem pull [MeasurableSpace Y] {p : Y → Prop} {f : X → Y} (h : BM p)
    (hf : Measurable f) : BM (fun x => p (f x)) := hf h

theorem eq [MeasurableSpace Y] [MeasurableEq Y] {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g) : BM (fun x => f x = g x) :=
  measurableSet_eq_fun hf hg

theorem bool [DecidablePred p] (h : BM p) : Measurable (fun x => decide (p x)) := by
  have he : (fun x => decide (p x)) = (fun x => if p x then true else false) := by
    funext x
    by_cases hx : p x <;> simp [hx]
  rw [he]
  exact Measurable.ite h measurable_const measurable_const

theorem code {f : X → I} [MeasurableSpace I] [MeasurableSingletonClass I]
    (hf : Measurable f) (i : I) : BM (fun x => f x = i) :=
  hf (measurableSet_singleton _)

theorem test {f : X → I} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (hf : Measurable f) (r : I → Prop) : BM (fun x => r (f x)) :=
  hf ((Set.to_countable _).measurableSet)

theorem test₂ [MeasurableSpace I] [MeasurableSpace J] [Countable I] [Countable J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] {f : X → I} {g : X → J}
    (hf : Measurable f) (hg : Measurable g) (r : I → J → Prop) :
    BM (fun x => r (f x) (g x)) :=
  BM.test (hf.prodMk hg) (fun z => r z.1 z.2)

theorem index [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {f : X → I} {r : X → I → Prop} (hf : Measurable f)
    (hr : ∀ i, BM (fun x => r x i)) : BM (fun x => r x (f x)) :=
  (BM.ex (r := fun x i => f x = i ∧ r x i)
    (fun i => (BM.code hf i).conj (hr i))).of_iff (by simp)

end BM

variable [MeasurableSpace Y]

theorem pick_meas [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {f : X → I} {g : X → I → Y} (hf : Measurable f)
    (hg : ∀ i, Measurable (fun x => g x i)) : Measurable (fun x => g x (f x)) :=
  (measurable_from_prod_countable_left (f := fun z : X × I => g z.1 z.2) hg).comp
    (measurable_id.prodMk hf)

theorem count_map [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {f : X → I} (hf : Measurable f) (g : I → Y) : Measurable (fun x => g (f x)) :=
  (measurable_of_countable g).comp hf

theorem count_map₂ [MeasurableSpace I] [MeasurableSpace J] [Countable I] [Countable J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] {f : X → I} {g : X → J}
    (hf : Measurable f) (hg : Measurable g) (r : I → J → Y) :
    Measurable (fun x => r (f x) (g x)) :=
  count_map (hf.prodMk hg) (fun z => r z.1 z.2)

theorem measurable_by_fibers [Countable Y] {f : X → Y}
    (h : ∀ y, BM (fun x => f x = y)) : Measurable f := by
  intro s _
  have he : f ⁻¹' s = ⋃ y : s, {x | f x = y.val} := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion (fun i => h i.val)

/-- Least natural witness with an explicit fallback. -/
def first (p : ℕ → Prop) : ℕ := if h : ∃ i, p i then Nat.find h else 0

theorem first_spec {p : ℕ → Prop} (h : ∃ i, p i) : p (first p) := by
  rw [first,dif_pos h]
  exact Nat.find_spec h

theorem first_le {p : ℕ → Prop} {i : ℕ} (h : p i) : first p ≤ i := by
  rw [first,dif_pos (show ∃ i, p i from ⟨i,h⟩)]
  exact Nat.find_min' _ h

theorem first_min {p : ℕ → Prop} {i : ℕ} (h : i < first p) : ¬ p i :=
  fun hi => (Nat.not_le_of_gt h) (first_le hi)

theorem first_meas {r : X → ℕ → Prop} (h : ∀ i, BM (fun x => r x i)) :
    Measurable (fun x => first (r x)) := by
  let s := fun x i => r x i ∨ ¬ ∃ j, r x j
  have he (x : X) : ∃ i, s x i := by
    by_cases h : ∃ i, r x i
    · exact ⟨_,Or.inl h.choose_spec⟩
    · exact ⟨0,Or.inr h⟩
  have heq : (fun x => first (r x)) = (fun x => Nat.find (he x)) := by
    funext x
    by_cases hx : ∃ i, r x i
    · exact le_antisymm (first_le ((Nat.find_spec (he x)).resolve_right (not_not.mpr hx)))
        (Nat.find_min' _ (Or.inl (first_spec hx)))
    · rw [first,dif_neg hx]
      exact (Nat.eq_zero_of_le_zero (Nat.find_min' _ (Or.inr hx : s x 0))).symm
  rw [heq]
  exact measurable_find he (fun k => (h k).disj (BM.ex h).neg)

end SolvableHyperfinite
