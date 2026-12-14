import SolvableProof.WordTree

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Overlap
open scoped Classical

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {p : ℕ}


def Active (w : Rows p) : Prop := ∃ K, Change w K 0
def height (w : Rows p) := first (fun K => Change w K 0)
def tree (w : Rows p) := paint w (height w+1) 0 0
def level (w : Rows p) := rank w 0 0

def distance (w : Rows p) (k : ℕ) :=
  first (fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w k j)

def stripe (w : Rows p) (k : ℕ) : Bool × Bool × Fin p :=
  (decide (distance w k % 2 = 0), decide (Change w k (distance w k)), w k 0)

abbrev Ink (p : ℕ) := Bool × Fin 3 × (Bool × Bool × Fin p)

def ink (w : Rows p) : Ink p :=
  (decide (Active w),tree w,stripe w (level w))

variable {w w' : Rows p} {δ : ℤ} {k : ℕ}

theorem Active.anchor (h : Active w) : Change w (height w) 0 := first_spec h

theorem Active.sees (h : Active w) : Visible w (level w) 0 :=
  (anchored h.anchor (Nat.zero_le _) (r := 0) (by simp)).2.2

theorem tree_ne (h : Aligned w w' δ) (hd : δ = 1 ∨ δ = -1) (hw : Active w) (hw' : Active w')
    (hlt : level w < level w') : tree w ≠ tree w' := by
  obtain ⟨i,hi⟩ := step_exists hd
  have hv (l : ℕ) : Visible w l (0+step i) ↔ Visible w' l 0 :=
    h.visible l (by omega) (by simp only [abs_le]; omega) (by simp; omega)
  have hu : level w' ≤ height w := by
    apply first_le (p := fun k => 0 ≤ k ∧ Visible w' k 0)
    exact ⟨Nat.zero_le _, (hv _).mp ⟨0,by simp only [abs_le]; omega,hw.anchor⟩⟩
  have hn : ¬Visible w (rank w 0 0) (0+step i) := fun e =>
    (Nat.not_le_of_gt hlt) (first_le (p := fun k => 0 ≤ k ∧ Visible w' k 0)
      ⟨Nat.zero_le _,(hv _).mp e⟩)
  have hr : rank w (0+step i) (level w+1) = level w' := by
    apply le_antisymm
    · exact first_le (p := fun k => level w+1 ≤ k ∧ Visible w k (0+step i))
        ⟨hlt,(hv _).mpr hw'.sees⟩
    · have hc := anchored hw.anchor (a := level w+1) (r := 0+step i)
        (by omega) (by simp only [abs_le]; omega)
      exact first_le (p := fun k => 0 ≤ k ∧ Visible w' k 0)
        ⟨Nat.zero_le _,(hv _).mp hc.2.2⟩
  let n := height w + height w' + 1
  unfold tree
  rw [paint_stable hw.anchor (Nat.zero_le _) (r := 0) (by simp) _ (n+1)
        (by omega) (by unfold n; omega),
      paint_stable hw'.anchor (Nat.zero_le _) (r := 0) (by simp) _ n
        (by omega) (by unfold n; omega)]
  have he := paint_equal h (r := 0+step i) (r' := 0) (by omega)
      hw.anchor hw'.anchor (a := level w+1) (b := 0)
      (by omega) (Nat.zero_le _) (by simp only [abs_le]; omega) (by simp) hr n
  rw [← he,paint]
  exact fun e => (freshColor_ne (d := 2) (fun j =>
    if Visible w (rank w 0 0) (0+step j) then 0 else
      paint w n (0+step j) (rank w 0 0+1)) i) (by rw [if_neg hn]; exact e)

theorem dist_spec (h : Visible w k 0) :
    distance w k ≤ k+1 ∧ ∃ j : ℤ, |j| = (distance w k : ℤ) ∧ Change w k j := by
  obtain ⟨a,ha,hc⟩ := h
  let P := fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w k j
  have hP : P (k+1) := ⟨a,by simpa using ha,hc⟩
  obtain ⟨j,hj,hj'⟩ := first_spec (p := P) ⟨_,hP⟩
  have hmin := first_le (p := P) (i := j.natAbs) ⟨j,by simp,hj'⟩
  refine ⟨first_le (p := P) hP, j, le_antisymm hj ?_, hj'⟩
  simpa [P,distance] using (Int.ofNat_le.mpr hmin)

theorem dist_le (h : Aligned w w' δ) (hd : δ = 1 ∨ δ = -1) (hw' : Visible w' k 0) :
    distance w k ≤ distance w' k + 1 := by
  obtain ⟨hb,j,hj,hc⟩ := dist_spec hw'
  have h1 := abs_le.mp (le_of_eq hj)
  refine first_le (p := fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w k j)
    ⟨j+δ,by rw [abs_le]; omega,?_⟩
  exact (h.change k rfl (by rw [abs_le]; omega) (by rw [abs_le]; omega)).mpr hc

theorem stripe_ne (h : Aligned w w' 1) (hw : Visible w k 0) (hw' : Visible w' k 0) :
    stripe w k ≠ stripe w' k := by
  intro e
  simp only [stripe,Prod.mk.injEq,decide_eq_decide] at e
  have hl := dist_le h (Or.inl rfl) hw'
  have hr := dist_le h.swap (Or.inr rfl) hw
  have he : distance w k = distance w' k := by
    have hh := e.1
    omega
  obtain ⟨hb,j,hj,hc⟩ := dist_spec hw
  obtain ⟨hb',j',hj',hc'⟩ := dist_spec hw'
  by_cases h0 : distance w k = 0
  · rw [h0, Nat.cast_zero, abs_eq_zero] at hj
    subst j
    exact hc (e.2.2.trans (h k 1 0 (by decide) (by simp; omega) (by simp; omega)).symm)
  by_cases hp : Change w k (distance w k)
  · have hh := (h.change k (show (distance w k:ℤ) = ((distance w k:ℤ)-1)+1 by omega)
        (by rw [abs_le]; omega) (by rw [abs_le]; omega)).mp hp
    have hmin : distance w' k ≤ distance w k-1 :=
      first_le (p := fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w' k j)
        ⟨(distance w k:ℤ)-1,by rw [abs_le]; omega,hh⟩
    omega
  · have hnp := mt e.2.1.mpr hp
    have hne : j' ≠ (distance w' k:ℤ) := by rintro rfl; contradiction
    have hneg : j' = -(distance w' k:ℤ) := by
      rcases le_total 0 j' with hj0|hj0
      · rw [abs_of_nonneg hj0] at hj'; contradiction
      · rw [abs_of_nonpos hj0] at hj'; omega
    have hh := (h.change k (r' := j') rfl
        (by rw [abs_le]; omega) (by rw [abs_le]; omega)).mpr hc'
    have hmin : distance w k ≤ distance w' k-1 :=
      first_le (p := fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w k j)
        ⟨j'+1,by rw [abs_le]; omega,hh⟩
    omega

theorem ink_ne (h : Aligned w w' δ) (hd : δ = 1 ∨ δ = -1) (hw : Active w) :
    ink w ≠ ink w' := by
  intro e
  simp only [ink,Prod.mk.injEq,decide_eq_decide] at e
  have hw' := e.1.mp hw
  rcases lt_trichotomy (level w) (level w') with hl|hl|hl
  · exact tree_ne h hd hw hw' hl e.2.1
  · have ee := e.2.2
    rw [hl] at ee
    have hv := hw.sees
    rw [hl] at hv
    rcases hd with rfl|rfl
    · exact stripe_ne h hv hw'.sees ee
    · exact stripe_ne (by simpa using h.swap) hw'.sees hv ee.symm
  · exact tree_ne h.swap (by omega) hw' hw hl e.2.1.symm

end SolvableHyperfinite.Overlap
