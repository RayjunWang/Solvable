import SolvableProof.Exhaust
import Definitions.Def_HellmanLevy_CBER_IsHyperfinite
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

set_option autoImplicit false

namespace SolvableHyperfinite

/-- Every Borel action of a countable solvable group on a standard Borel
space has a hyperfinite orbit equivalence relation. -/
theorem solvableOrbit_hyperfinite (G X : Type*) [Group G] [Countable G] [Group.IsSolvable G]
    [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by
  exact Orbit.exhaust G X

end SolvableHyperfinite
