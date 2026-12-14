import SolvableProof.Advance
import Mathlib.Order.Interval.Finset.Nat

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

/-- Blocks between consecutive squares give arbitrarily long runs.
The family count of a whole block is fixed before choosing the radii. -/
def dates (n : ℕ) := Finset.Ioc (n^2) ((n+1)^2)

theorem date_in (n p : ℕ) : p ∈ dates n ↔ n^2 < p ∧ p ≤ (n+1)^2 := Finset.mem_Ioc

theorem date_gt (h : p ∈ dates n) : n < p :=
  lt_of_le_of_lt (Nat.le_self_pow (by decide) n) ((date_in n p).mp h).1

abbrev Pieces (C : Config D π) (n : ℕ) := Σ p : dates n, Fin (count C p.val)

def total (C : Config D π) (n : ℕ) := Fintype.card (Pieces C n)

def enumerate (C : Config D π) (n : ℕ) : Pieces C n ≃ Fin (total C n) :=
  Fintype.equivFin _

def indexCost (C : Config D π) (n a : ℕ) := (4*total C (n+1)+4)*(n+a)

def request (C : Config D π) (p a : ℕ) :=
  (Finset.range (p+1)).sup (fun n => indexCost C n a)

theorem request_le (h : n ≤ p) (e : m ≤ b) : indexCost C n m ≤ request C p b :=
  (Nat.mul_le_mul_left (4*total C (n+1)+4) (Nat.add_le_add_left e n)).trans
    (Finset.le_sup (f := fun n => indexCost C n b) (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))

structure Day (C : Config D π) (p : ℕ) where
  B : State C p
  E : Signal C
  F : Batch D.toAmbient (count C p)
  m : ℕ
  d : ℕ

structure Next (B : Day C p) (A : Day C (p+1)) : Prop where
  shift : Shift B.B A.B A.E
  cost : B.m + request C p B.m + A.d ≤ A.m
  bound : bounded D A.F A.d
  sep : A.F.Apart (D.U (request C p B.m))
  cover : ∀ ⦃x y⦄, (∀ i, ¬A.E.Full (p+1) i x) → D.U (p+1) x y → A.F.dom y

theorem next_day [IsMulCommutative π.ker] (B : Day C p) : ∃ A, Next B A := by
  obtain ⟨B',E,h,Y,d,hd,hs,hc⟩ := advance B.B (request C p B.m)
  exact ⟨⟨B',E,Y,B.m + request C p B.m + d,d⟩,h,le_rfl,hd,hs,hc⟩

structure Run (C : Config D π) where
  day : ∀ p, Day C p
  step : ∀ p, Next (day p) (day (p+1))

theorem run [IsMulCommutative π.ker] (C : Config D π) : Nonempty (Run C) := by
  let z : Day C 0 := ⟨State.zero _,⟨fun _ _ => False,fun _ => BM.const _⟩,.empty _ _,0,0⟩
  let f : ∀ p, Day C p := Nat.rec z (fun _ B => (next_day B).choose)
  exact ⟨f,fun p => (next_day (f p)).choose_spec⟩

namespace Run

variable (R : Run C)

theorem mono : Monotone (fun p => (R.day p).m) := by
  apply monotone_nat_of_le_succ
  intro p
  have h := (R.step p).cost
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h)

def pool (n : ℕ) : Batch D.toAmbient (total C n) :=
  ⟨fun j => let d := (enumerate C n).symm j
            (R.day d.1.val).F.atI d.2⟩

theorem pool_dom (h : p ∈ dates n) (hx : (R.day p).F.dom x) :
    (R.pool n).dom x := by
  obtain ⟨j,hj⟩ := hx
  let A (d : Pieces C n) := ((R.day d.1.val).F.atI d.2).dom x
  obtain ⟨i,hi⟩ := (enumerate C n).symm.surjective ⟨⟨p,h⟩,j⟩
  refine ⟨i,?_⟩
  change A ((enumerate C n).symm i)
  rw [hi]
  exact hj

theorem pool_sub (e : (R.pool n).test x y) :
    x = y ∨ ∃ p ∈ dates n, (R.day p).F.test x y := by
  rcases e with a|⟨i,e⟩
  · exact Or.inl a
  let d := (enumerate C n).symm i
  exact Or.inr ⟨d.1.val,d.1.property,Or.inr ⟨d.2,e⟩⟩

end Run

end Parallel
end SolvableHyperfinite
