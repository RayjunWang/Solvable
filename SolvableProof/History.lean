import SolvableProof.Trials

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

namespace Trials

variable {s : Serial J} {l c : J → ℕ} {Q : J → Job D I} {i j : J}
  (V : Trials H s l Q c b)

def number (i : J) (h : X → ℕ) (x : X) :=
  choice (V.plan.K i+2) (l i) (h x)

def side (i : J) (h : X → ℕ) (x : X) :=
  stripe (V.plan.K i+2) (l i) (h x)

/-- Selected outputs and the witness of the trial supplying each move. -/
structure Picked (i : J) where
  h : X → ℕ
  Y : Answer (Q i) (2*b)
  trace : ∀ ⦃x g y⦄, Y.Uses x g y → (V.stage i (V.number i h x)).Uses x g y

abbrev Past (i : J) := ∀ j, s.Before j i → V.Picked j

variable [Finite I]

def old (i : J) (P : V.Past i) :=
  pool s i (Q := Q) (b := 2*b) fun j hj => (P j hj).Y

def need (i : J) (P : V.Past i) :=
  requests s i H (l i) (Q := Q) (b := 2*b) fun j hj => (P j hj).Y

def Ready (i : J) (P : V.Past i) (A : V.Picked i) :=
  A.Y.Valid H (V.need i P) ∧
  H.Speed ((V.old i P).sum (mass A.Y)) (post (V.plan.K i) (l i)) A.h ∧
  ∀ j hj x, (P j hj).h x ≤ A.h x

structure History (i : J) (P : V.Past i) (f : X → ℕ) : Prop where
  runs : H.Speed (V.old i P) (V.plan.K i) f
  above : ∀ j hj x, (P j hj).h x ≤ f x
  positive : ∀ j hj x, 1 ≤ (P j hj).h x

theorem history (i : J) (P : V.Past i)
    (hp : ∀ j (hj : s.Before j i), V.Ready j (fun k hk => P k (s.trans hk hj)) (P j hj)) :
    ∃ f, V.History i P f := by
  have pos := fun j hj x => (hp j hj).2.1.low x
  by_cases hi : (s.prev i).Nonempty
  · obtain ⟨j,hj,hmax⟩ := s.greatest i hi
    have ho := (hp j hj).2.1
    refine ⟨(P j hj).h, speed_mono ho (V.plan.later hj) ?_, ?_,pos⟩
    · intro x y e
      rcases pool_iff.mp e with e|⟨g,k,hk,a⟩
      · exact Or.inl (pool_iff.mpr (Or.inl e))
      rcases hmax k hk with rfl|hl
      · exact Or.inr (mass_iff.mpr (Or.inr ⟨g,a⟩))
      · exact Or.inl (pool_iff.mpr (Or.inr ⟨g,k,hl,a⟩))
    · intro k hk x
      rcases hmax k hk with rfl|hl
      · exact le_rfl
      · exact (hp j hj).2.2 k hl x
  · refine ⟨fun _ => 1, speed_mono (Speed.initial H (V.old i P)) (V.plan.pos _) le_rfl,
      ?_,pos⟩
    exact fun j hj _ => (hi ⟨j,s.mem.mpr hj⟩).elim

variable {V} {P : V.Past i} {f : X → ℕ}

theorem History.earlier_index (a : V.History i P f)
    (h : f x ≤ p) (e : H.travel (V.old i P) (max (2*p) (l i)) x y)
    (j) (hj : s.Before j i) :
    V.order.Before (j,V.number j (P j hj).h y) (i,p) := by
  apply V.before.1 _ _ _ _ hj
  exact V.plan.limit_le hj (a.above j hj y)
    ((a.runs.along e).trans (Nat.mul_le_mul_left _ h)) (a.positive j hj y)

end Trials

end Merge

end Sys
end SolvableHyperfinite
