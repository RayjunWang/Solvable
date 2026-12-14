import SolvableProof.Pool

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

def post (K d : ℕ) := K+2+base (K+2) d

structure Schedule (s : Serial J) (d : J → ℕ) where
  K : J → ℕ
  pos : ∀ i, 1 ≤ K i
  later : ∀ ⦃i j⦄, s.Before j i → post (K j) (d j) ≤ K i

theorem schedule (s : Serial J) (d : J → ℕ) : Nonempty (Schedule s d) := by
  let P := fun i (f : ∀ j, s.Before j i → ℕ) (a : ℕ) =>
    1 ≤ a ∧ ∀ j (h : s.Before j i), post (f j h) (d j) ≤ a
  have h : ∀ i f, ∃ a, P i f a := by
    intro i f
    let w := fun j : s.prev i => post (f _ (s.mem.mp j.property)) (d j.val)
    refine ⟨Finset.univ.sup w + 1,by omega,?_⟩
    intro j hj
    exact Nat.le_succ_of_le (Finset.le_sup (f := w)
      (Finset.mem_univ (⟨j,s.mem.mpr hj⟩ : s.prev i)))
  obtain ⟨f,hf⟩ := s.fill (A := fun _ => ℕ) P (fun i f _ => h i f)
  exact ⟨f,fun i => (hf i).1,fun i j hj => (hf i).2 j hj⟩

/-- Upper bounds for powers of tests in the expansion of the new cells. -/
def span : ℕ → ℕ
  | 0 => 0
  | n+1 => (span n+2*n+span n)+1+(span n+2*n+span n)

def depth (d p : ℕ) := d + 2*p + 2*(span p+2*p+span p)

variable {s : Serial J} {l : J → ℕ} {i j : J}
namespace Schedule

def limit (P : Schedule s l) (i : J) (p : ℕ) :=
  P.K i * stretch (P.K i) (max (2*p) (l i)) * p

theorem limit_le (P : Schedule s l) (hj : s.Before j i)
    {u v : ℕ} (hu : u ≤ v)
    (hv : v ≤ stretch (P.K i) (max (2*p) (l i))*p) (h : 1 ≤ u) :
    choice (P.K j+2) (l j) u ≤ P.limit i p := by
  have hl : base (P.K j+2) (l j) ≤ P.K i := by
    have := P.later hj
    unfold post at this
    omega
  unfold limit
  rw [mul_assoc]
  exact (choice_le _ _ h).trans (Nat.mul_le_mul hl (hu.trans hv))

end Schedule

variable {R S : Test D.toAmbient}

theorem speed_mono {K L : ℕ} {h : X → ℕ} (hh : H.Speed R K h)
    (hl : K ≤ L) (hr : S ≤ R) : H.Speed S L h :=
  ⟨hh.pos.trans hl,hh.low,hh.bm,fun k _ _ e =>
    (hh.gain k (e.elim (fun a => Or.inl a) (fun a => Or.inr (hr a)))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))⟩

theorem step_mono (H : Home D) (h : R ≤ S) (k : p ≤ q) :
    H.step R p ≤ H.step S q :=
  Test.sum_le (le_trans (H.up k) (Test.left _ _)) (le_trans h (Test.right _ _))

theorem travel_mono (H : Home D) (h : R ≤ S) (k : p ≤ q) :
    H.travel R p ≤ H.travel S q :=
  Test.power_le (step_mono H h k) k

/-- A common radius for a whole expansion, including all earlier rounds. -/
theorem span_bound {k : ℕ} {R : ℕ → Test D.toAmbient} {F : ℕ → Batch D.toAmbient k}
    (hm : Monotone R) (hf : ∀ n, (F n).test ≤ R (n+1)) (H : Home D) (p : ℕ) :
    Visits.bound (fun n => H.travel (R n) (2*n)) F p ≤
      (H.step (R p) (2*p)).power (span p) := by
  induction p with
  | zero =>
    intro x y h
    change x = y at h
    rw [h]
    exact (Test.power _ _).self _
  | succ p ih =>
    rw [Visits.bound,span]
    have h := step_mono H (hm (Nat.le_succ p)) (show 2*p ≤ 2*(p+1) by omega)
    have hb := le_trans ih (Test.power_le h le_rfl)
    have hv := Test.power_le h (le_refl (2*p))
    have hf' := le_trans (hf p) (le_trans (Test.right (H.ball (2*(p+1))) _)
      (Test.le_power _ (le_refl 1)))
    exact Test.via_power (Test.via_power hb hv) hf'

theorem shell_bound {k : ℕ} {R : ℕ → Test D.toAmbient} {F : ℕ → Batch D.toAmbient k}
    (hm : Monotone R) (hf : ∀ n, (F n).test ≤ R (n+1)) (H : Home D) (d p : ℕ) :
    (Visits.shell (fun n => H.travel (R n) (2*n)) F p).power 2 ≤
      H.travel (R p) (depth d p) := by
  have hb := span_bound hm hf H p
  have hs := Test.via_power hb (le_refl ((H.step (R p) (2*p)).power (2*p)))
  exact le_trans (Test.power_power hs 2)
    (Test.power_le (H.grow _ (by unfold depth; omega)) (by unfold depth; omega))

end Merge

end Sys
end SolvableHyperfinite
