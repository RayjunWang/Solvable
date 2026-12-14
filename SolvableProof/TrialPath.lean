import SolvableProof.History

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

theorem extend_demand {A : Trace G X} (h : demand H d A x g y) (hm : d ≤ m) :
    demand H m A x g y := by
  have hh : Walk (includeMoves H m A) d x g y := by
    apply Walk.map h
    rintro u a v (e|e)
    · exact Or.inl ⟨e.1.mono hm,H.mono hm e.2⟩
    · exact Or.inr e
  have ht : ∀ k ≥ d, Walk (includeMoves H m A) k x g y := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => exact hh
    | succ k _ ih =>
      have he : includeMoves H m A y 1 y := Or.inl ⟨.refl _ _ _,(H.row m).refl _⟩
      simpa only [one_mul] using Walk.more ih he
  exact ht m hm

namespace Trials
variable {s : Serial J} {l c : J → ℕ} {Q : J → Job D I} {i j : J}
  (V : Trials H s l Q c b)

variable [Finite I]

def active (i : J) (P : V.Past i) :=
  earlier s i (Q := Q) (b := 2*b) fun j hj => (P j hj).Y

def existing (i : J) (p : ℕ) :=
  earlier V.order (i,p) (Q := extra Q c) fun a _ => V.Y a

variable {V} {P : V.Past i} {f : X → ℕ}

theorem History.path (a : V.History i P f) (h : f x ≤ p) (hn : n ≤ max (2*p) (l i))
    (e : demand H n (V.active i P) x g y) :
    demand H n (V.existing i p) x g y := by
  apply Walk.change e
  intro k u z t w hk he r
  rcases r with r|⟨j,hj,hg⟩
  · exact Or.inl r
  have he' : (H.step (V.old i P) n).path k x z := by
    apply he.path
    rintro u a v (hu|hu)
    · exact Or.inl ⟨hu.1.u,hu.2⟩
    · exact Or.inr (pool_iff.mpr (Or.inr ⟨_,hu⟩))
  have h₀ : H.travel (V.old i P) (max (2*p) (l i)) x z :=
    H.farther _ hn (Test.path_mono he' hk.le)
  exact Or.inr ⟨_,a.earlier_index h h₀ j hj,(P j hj).trace hg⟩

theorem History.zone (a : V.History i P f) (p : ℕ)
    ⦃x y⦄ (h : f x ≤ p) (e : H.travel (V.old i P) (2*p) x y) : V.zone i p x y := by
  obtain ⟨g,hg⟩ := lift_request (s := s) (i := i) (Q := Q)
    (Y := fun j hj => (P j hj).Y) e
  have hp := a.path h (le_max_left _ _) hg
  exact request_path (s := V.order) (i := (i,p)) (Q := extra Q c) (Y := fun a _ => V.Y a) hp

theorem History.test (a : V.History i P f) (h : f x ≤ p)
    (e : V.need i P x g y) :
    demand H (depth (l i) p) (V.existing i p) x g y :=
  extend_demand (a.path h (le_max_right _ _) e) (by unfold depth; omega)

theorem History.rare (a : V.History i P f) :
    D.Small (H.high (V.old i P) (trial f (V.row i))) :=
  small_high (V.zone_control i) (V.row_control i) (V.far i) a.zone

end Trials

end Merge

end Sys
end SolvableHyperfinite
