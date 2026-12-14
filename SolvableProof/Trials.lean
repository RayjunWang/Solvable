import SolvableProof.Schedule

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

def extra (Q : J → Job D I) (c : J → ℕ) (a : J × ℕ) := (Q a.1).add (c a.1)

/-- A simultaneous solution with one more level on the new list of trials. -/
structure Trials (H : Home D) (s : Serial J) (l : J → ℕ) (Q : J → Job D I)
    (c : J → ℕ) (b : ℕ) where
  plan : Schedule s l
  order : Serial (J × ℕ)
  before : s.Ordered plan.limit order
  Y : ∀ a, Answer (extra Q c a) b
  valid : Success order H (extra Q c) (fun a => depth (l a.1) a.2) Y

namespace Trials

variable {s : Serial J} {l c : J → ℕ} {Q : J → Job D I} {i j : J}
  (V : Trials H s l Q c b)


def stage (i : J) (p : ℕ) : Answer ((Q i).add (c i)) b := V.Y (i,p)

def row (i : J) (p : ℕ) : Batch D.toAmbient (b*c i) := ((V.stage i p).layer none).F

theorem row_control (i : J) (p : ℕ) : H.Controls (V.row i p).test :=
  (V.valid (i,p)).1 none

variable [Finite I]

def all (i : J) (p : ℕ) : Test D.toAmbient :=
  pool V.order (i,p) (Q := extra Q c) fun a _ => V.Y a

theorem all_control (i : J) (p : ℕ) : H.Controls (V.all i p) :=
  pool_control (Y := fun a _ => V.Y a) fun j _ => (V.valid j).1

theorem all_mono (i : J) : Monotone (V.all i) := by
  intro p q h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact pool_mono V.Y (V.before.2 i q p h)

theorem row_le (i : J) (p) : (V.row i p).test ≤ V.all i (p+1) := by
  apply Batch.test_le
  intro a x y e
  obtain ⟨g,hg⟩ := ((V.stage i p).layer none).enough a e
  exact pool_iff.mpr (Or.inr ⟨g,(i,p),V.before.2 i (p+1) p (by omega),none,hg⟩)

def zone (i : J) (p : ℕ) := H.travel (V.all i p) (2*p)
theorem zone_control (i : J) (p) : H.Controls (V.zone i p) :=
  ((H.controls_ball _).sum (V.all_control i p)).power _

theorem far (i : J) : Visits.Far (V.zone i) (V.row i) := by
  intro p a x y hx hy e
  have ha := shell_bound (V.all_mono i) (V.row_le i) H (l i) p e
  obtain ⟨g,hg⟩ := lift_request (s := V.order) (i := (i,p)) (Q := extra Q c)
    (Y := fun a _ => V.Y a) ha
  exact (V.valid (i,p)).2.2 none a hx hy hg (Set.mem_univ _) 
    ((H.travel (V.all i p) (depth (l i) p)).ambient ha)

end Trials

end Merge

end Sys
end SolvableHyperfinite
