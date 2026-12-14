import SolvableProof.Substitution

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

/-- Sufficient path length for the multiplication of tests in the
division construction. -/
def size (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2*k+2)*(size k n+1)+1+(2*k+2)*(size k n+1)

def length (k n : ℕ) := n+(4*k+4)*(size k n+1)

variable {R : ℕ → Test D.toAmbient} {F : ℕ → Batch D.toAmbient n}

theorem cap_le (hm : Monotone R) (hf : ∀ m, (F m).test ≤ R (m+1)) (H : Home D)
    (m : ℕ) : H.cap (k := fun _ => n) F m ≤ (H.step (R m) m).power (size n m) := by
  induction m with
  | zero =>
    intro x y e
    change x = y at e
    rw [e]
    exact (Test.power _ _).self _
  | succ m ih =>
    have h := step_mono H (hm (Nat.le_succ m)) (Nat.le_succ m)
    have h₁ := le_trans ih (Test.power_le h (Nat.le_succ (size n m)))
    have h₂ : H.ball m ≤ (H.step (R (m+1)) (m+1)).power (size n m+1) :=
      le_trans (Test.left _ _) (le_trans h (Test.le_power _ (by omega)))
    have h₃ : (F m).test ≤ (H.step (R (m+1)) (m+1)).power 1 :=
      le_trans (hf m) (le_trans (Test.right _ _) (Test.le_power _ le_rfl))
    rw [Home.cap,size]
    exact Test.via_power (Test.power_power (Test.sum_le h₂ h₁) _) h₃

theorem target_le (hm : Monotone R) (hf : ∀ m, (F m).test ≤ R (m+1)) (H : Home D)
    (m : ℕ) : H.target (k := fun _ => n) F m ≤ H.travel (R m) (length n m) := by
  have h₁ := le_trans (cap_le hm hf H m) (Test.power_le le_rfl (Nat.le_succ _))
  have h₂ : H.ball m ≤ (H.step (R m) m).power (size n m+1) :=
    le_trans (Test.left _ _) (Test.le_power _ (by omega))
  exact le_trans (Test.power_power (Test.sum_le h₂ h₁) (4*n+4))
    (Test.power_le (H.grow _ (by unfold length; omega)) (by unfold length; omega))

def root (D : Sys G X) {V : X → Prop} (hv : BM V) (c : ℕ) : Job D Unit where
  dom := V
  bm := hv
  count _ := c
  area _ := .full _
  allow _ := Set.univ
  keep _ := Set.univ

/-- Simultaneous separation and the division argument turn a finite
response strategy on an invariant domain into a regular exhaustion. -/
theorem merge {V : X → Prop} (hv : BM V) (hi : D.Inv V)
    {ss : List (Scale G)} (h : Plays H ss (root D hv c)) : D.Small V := by
  let k := 2^ss.length*c
  let Q := fun _ : ℕ => root D hv c
  obtain ⟨Y,hY⟩ := simultaneous H ss Unit ℕ Serial.nat Q (length k) (fun _ => h)
  let F : ℕ → Batch D.toAmbient k := fun m => ((Y m).layer ()).F
  let R := fun m => pool Serial.nat m (Q := Q) fun j _ => Y j
  have hm : Monotone R := by
    intro a b e
    rcases e.eq_or_lt with rfl|e
    · exact le_rfl
    · exact pool_mono (s := Serial.nat) Y e
  have hf (n : ℕ) : (F n).test ≤ R (n+1) := by
    apply Batch.test_le
    intro r x y e
    obtain ⟨g,hg⟩ := ((Y n).layer ()).enough r e
    exact pool_iff.mpr (Or.inr ⟨g,n,Nat.lt_succ_self _,(),hg⟩)
  have hs (n : ℕ) : (F n).Apart (H.target (k := fun _ => k) F n).rel := by
    intro r x y hx hy he
    have ht := target_le hm hf H n he
    obtain ⟨g,hg⟩ := lift_request (s := Serial.nat) (i := n) (Q := Q)
      (Y := fun j _ => Y j) ht
    exact (hY n).2.2 () r hx hy hg (Set.mem_univ _) ((H.target F n).ambient he)
  obtain ⟨P,_,hp,hp',hb⟩ := (Small.count fun m => (hY m).2.1).hull
  have hc : D.Small (fun x => V x ∧ ¬P x) := by
    apply H.divide_control (k := fun _ => k) F (fun n => (hY n).1 ()) hs
    intro x hx y e
    refine ⟨0,?_⟩
    intro n _
    by_contra hn
    apply hp.neg e hx.2
    exact hb _ ⟨n,hi e hx.1,by rintro ⟨⟨⟩,hy⟩; exact hn hy⟩
  exact (hp'.or hc).sub fun x hx => or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩

end Merge

end Sys
end SolvableHyperfinite
