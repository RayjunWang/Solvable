import SolvableHyperfinite

set_option autoImplicit false

#check SolvableHyperfinite.solvableOrbit_hyperfinite
#print axioms SolvableHyperfinite.solvableOrbit_hyperfinite

/-- Check the result with explicit solvability, measurability and exhaustion
conditions, using the convention that a group element sends x to y. -/
theorem SolvableHyperfinite.orbitExhaustion (G X : Type*) [Group G] [Countable G]
    [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    (hG : ∃ n : ℕ, derivedSeries G n = ⊥)
    (hX : ∀ g : G, Measurable (fun x : X => g • x)) :
    ∃ F : ℕ → X → X → Prop, (∀ n, Equivalence (F n)) ∧
      (∀ n, MeasurableSet {p : X × X | F n p.1 p.2}) ∧
      (∀ n x, {y | F n x y}.Finite) ∧
      (∀ n x y, F n x y → F (n + 1) x y) ∧
      ∀ x y, (∃ g : G, g • x = y) ↔ ∃ n, F n x y := by
  let _ : Group.IsSolvable G := ⟨hG⟩
  let _ : MeasurableConstSMul G X := ⟨hX⟩
  obtain ⟨F, he, hb, hf, hm, hu⟩ := SolvableHyperfinite.solvableOrbit_hyperfinite G X
  refine ⟨F, he, hb, hf, hm, fun x y => ?_⟩
  rw [← hu x y]
  change y ∈ MulAction.orbit G x ↔ x ∈ MulAction.orbit G y
  exact MulAction.mem_orbit_symm

#print axioms SolvableHyperfinite.orbitExhaustion
