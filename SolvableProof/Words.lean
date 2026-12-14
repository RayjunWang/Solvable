import SolvableProof.WordColor

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Overlap
open scoped Classical

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {p : ℕ}


variable {X : Type*} [MeasurableSpace X] {w : X → Rows p}

/-- Entrywise Borel rows. -/
def BRows (w : X → Rows p) := ∀ k j, Measurable (fun x => w x k j)

theorem BRows.change (hw : BRows w) (k j) : BM (fun x => Change (w x) k j) :=
  (BM.eq (hw k _) (hw k _)).neg

theorem BRows.visible (hw : BRows w) (k r) : BM (fun x => Visible (w x) k r) :=
  BM.ex fun _ => (BM.const _).conj (hw.change k _)

theorem BRows.rank (hw : BRows w) (r a) : Measurable (fun x => Overlap.rank (w x) r a) :=
  first_meas fun k => (BM.const _).conj (hw.visible k r)

theorem BRows.paint (hw : BRows w) (d : ℕ) (r a) :
    Measurable (fun x => Overlap.paint (w x) d r a) := by
  induction d generalizing r a with
  | zero => simp only [Overlap.paint]; exact measurable_const
  | succ d ih =>
    simp only [Overlap.paint]
    apply count_map _ (freshColor (d := 2))
    apply measurable_pi_lambda
    intro i
    apply pick_meas (g := fun x k =>
        if Visible (w x) k (r+step i) then (0 : Fin 3)
        else Overlap.paint (w x) d (r+step i) (k+1)) (hw.rank r a)
    intro k
    exact Measurable.ite (hw.visible k _) measurable_const (ih _ _)

theorem BRows.stripe (hw : BRows w) (k) : Measurable (fun x => Overlap.stripe (w x) k) := by
  have hd : Measurable (fun x => distance (w x) k) :=
    first_meas fun _ => BM.ex fun _ => (BM.const _).conj (hw.change k _)
  have hc : BM (fun x => Change (w x) k (distance (w x) k)) :=
    BM.index (r := fun x (a : ℕ) => Change (w x) k a) hd (fun _ => hw.change _ _)
  exact (BM.test hd (fun n => n % 2 = 0)).bool.prodMk (hc.bool.prodMk (hw k 0))

theorem BRows.ink (hw : BRows w) : Measurable (fun x => Overlap.ink (w x)) := by
  have ha : BM (fun x => Active (w x)) := BM.ex fun k => hw.change k 0
  have hh : Measurable (fun x => height (w x)) := first_meas fun k => hw.change k 0
  have ht : Measurable (fun x => tree (w x)) :=
    pick_meas (g := fun x d => Overlap.paint (w x) (d+1) 0 0)
      hh (fun _ => hw.paint _ _ _)
  exact ha.bool.prodMk (ht.prodMk
    (pick_meas (g := fun x k => Overlap.stripe (w x) k) (hw.rank 0 0) hw.stripe))

/-- Only a linear window of each row is supplied to the coloring rule. -/
def trim (w : Rows p) : Rows p := fun k j =>
  if |j| ≤ 5*((k:ℤ)+1) then w k j else w k 0

def color (w : Rows p) : Ink p := ink (trim w)

theorem BRows.color (hw : BRows w) : Measurable (fun x => Overlap.color (w x)) := by
  apply BRows.ink (w := fun x => trim (w x))
  intro k j
  by_cases he : |j| ≤ 5*((k:ℤ)+1) <;> simp only [trim,he,↓reduceIte] <;> exact hw _ _

theorem color_congr {w w' : Rows p} (h : Aligned w w' 0) : color w = color w' := by
  apply congrArg ink
  funext k j
  unfold trim
  split
  · exact h _ _ _ (by simp) (by assumption) (by assumption)
  · exact h _ _ _ (by simp) (by simp; omega) (by simp; omega)

/-- Overlap coloring lemma with a finite Borel palette, including the case of
    finitely many changes at the origin. -/
theorem color_ne {w w' : Rows p} {δ : ℤ} (h : Aligned w w' δ)
    (hd : δ = 1 ∨ δ = -1) (hw : Active w) : color w ≠ color w' := by
  apply ink_ne _ hd
  · obtain ⟨k,hk⟩ := hw
    refine ⟨k,?_⟩
    have ha : |(0:ℤ)| ≤ 5*((k:ℤ)+1) := by simp; omega
    have hb : |(0:ℤ)+1| ≤ 5*((k:ℤ)+1) := by rw [abs_le]; omega
    simpa only [Change,trim, if_pos ha, if_pos hb] using hk
  · intro k a b e ha hb
    simp only [trim, if_pos ha, if_pos hb]
    exact h k a b e ha hb

end SolvableHyperfinite.Overlap
