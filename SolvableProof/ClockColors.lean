import SolvableProof.ClockIncrease

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

def BFrame (y : X → Frame) :=
  Measurable (fun x => (y x).len) ∧ ∀ k, Measurable (fun x => (y x).value k)

theorem BFrame.last {y : X → Frame} (hy : BFrame y) :
    Measurable (fun x => (y x).last) :=
  pick_meas (g := fun x k => (y x).value k) hy.1 hy.2

variable {F : X → Field}

theorem BField.frame (hf : BField F) (e n) : BFrame (fun x => Clock.frame (F x) e n) := by
  induction n with
  | zero => exact ⟨hf.shared _ _, hf.date _ _⟩
  | succ n ih =>
    let j := pos e (n+1)
    let y := fun x => Clock.frame (F x) e n
    have hc : Measurable (fun x => Clock.shared (F x) j (y x).last) :=
      pick_meas (g := fun x h => Clock.shared (F x) j h) ih.last (hf.shared j)
    refine ⟨count_map₂ ih.1 hc (· + ·),fun k => ?_⟩
    have hd : Measurable (fun x => Clock.date (F x) j (y x).last (k-(y x).len)) :=
      pick_meas (g := fun x a => Clock.date (F x) j a.1 (k-a.2)) (ih.last.prodMk ih.1)
        (fun a => hf.date _ _ _)
    exact Measurable.ite (BM.test ih.1 (fun n => k ≤ n)) (ih.2 k) hd

theorem BField.rising (hf : BField F) (e n) : BM (fun x => Clock.rising (F x) e n) := by
  apply BM.index (r := fun x h => Vertex (F x) (pos e (n+1)) h ∧
    0 < Clock.shared (F x) (pos e (n+1)) h) (hf.frame e n).last
  intro h
  exact (hf.vertex _ _).conj (BM.test (hf.shared _ _) (0 < ·))

theorem BField.risingColor (hf : BField F) (e) :
    Measurable (fun x => Clock.risingColor (F x) e) := by
  have hd (k) : Measurable (fun x => day (F x) e k) := (hf.frame e k).2 k
  have hw : Overlap.BRows (fun x => letters (F x) e) := fun k r =>
    Measurable.ite (BM.eq (hf.after₂ r (hd k) (hd k)) (hd (k+1))) measurable_const measurable_const
  exact (mark_meas (hf.rising e)).prodMk (Measurable.ite (BM.all (hf.rising e))
    hw.color measurable_const)

abbrev TestColor := Bool × Bool × (Fin 2 → Bool × Bool) ×
  (Fin 2 → (Bool × Bool) × Overlap.Ink 2)

/-- A fixed finite palette for equality of the clocks. -/
def testColor (F : Field) : TestColor :=
  (decide (Vertex F 0 0),orient F 0 (prior F 0 0),
    fun i => mark (flat F (Overlap.step i)), fun i => risingColor F (Overlap.step i))

theorem BField.color (hf : BField F) : Measurable (fun x => testColor (F x)) :=
  (hf.vertex 0 0).bool.prodMk ((hf.orient 0 (hf.prior 0 0)).prodMk
    ((measurable_pi_lambda _ (fun i => hf.flat (Overlap.step i))).prodMk
      (measurable_pi_lambda _ (fun i => hf.risingColor (Overlap.step i)))))

theorem Access.color_eq {F H : Field} (A : Access F H) (hf : Fair F) :
    testColor F = testColor H := by
  have hc := A.compare hf A.start (j := 0) (by decide)
  simp only [testColor,Prod.mk.injEq,decide_eq_decide]
  exact ⟨hc.vert,hc.dir,funext fun i => A.flat_eq hf (Overlap.steps i),
    funext fun i => A.rise_eq hf (Overlap.steps i)⟩

theorem clock_eq {F H : Field} (hf : Fair F) (hh : Fair H) (hs : Shift F H 1)
    (hc : testColor F = testColor H) (k : ℕ) :
    date F 0 0 k = date H 0 0 k := by
  simp only [testColor,Prod.mk.injEq,decide_eq_decide] at hc
  have hn : ¬Vertex F 0 0 := by
    intro hv
    have hh' := hc.1.mp hv
    rcases lt_trichotomy (shared F 0 0) (shared H 0 0) with hl|hl|hl
    · exact increase_ne hs (Or.inl rfl) hv hh' hl (congrFun hc.2.2.2 0)
    · apply tied_counts hf hh hs (Or.inl rfl) hv hh' hl hc.2.1
      intro e he
      obtain ⟨i,rfl⟩ := Overlap.step_exists he
      exact congrFun hc.2.2.1 i
    · exact increase_ne hs.swap (Or.inr rfl) hh' hv hl (congrFun hc.2.2.2 1).symm
  cases k with
  | zero => rfl
  | succ k => rw [hs.date]; exact of_not_not fun hx => hn ⟨k,hx⟩

end SolvableHyperfinite.Clock
