import SolvableProof.ClockFlat

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

variable {F H : Field} {e : ℤ}

theorem Shift.flat_time (hs : Shift F H e)
    (hp : prior F 0 0 = prior H 0 0) (ht : flatTime F e 1 = flatTime H e 0)
    (n : ℕ) : flatTime F e (n+1) = flatTime H e n := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    change hitPair F (pos e (n+1+1)) (prior F 0 0) (flatTime F e (n+1)) =
      hitPair H (pos e (n+1)) (prior H 0 0) (flatTime H e n)
    rw [pos_next e (n+1),hp,ih]
    simp only [hitPair, hs.after,show pos e (n+1)+1+e = pos e (n+1)+e+1 by omega]

theorem flat_ne (hf : Fair F) (hs : Shift F H e) (he : e = 1 ∨ e = -1)
    (hh : Vertex H 0 0) (hp : prior F 0 0 = prior H 0 0)
    (hlt : tick F 0 (prior F 0 0) < tick H 0 (prior H 0 0)) :
    mark (flat F e) ≠ mark (flat H e) := by
  have hl : prior F 0 0 < flatTime F e 0 := hf.tick_gt _ _
  change flatTime F e 0 < min _ _ at hlt
  have ha := after_existing hf (r := 0+e) (h := prior H 0 0)
    (b := flatTime F e 0-1) (by omega) (by rw [← hs.after]; omega)
  have hb := after_existing hf (r := 0+1+e) (h := prior H 0 0)
    (b := flatTime F e 0-1) (by omega) (by rw [← hs.after]; omega)
  have hj : pos e 1 = 0+e := by simp [pos]
  have hk : pos e 1+1 = 0+1+e := by omega
  rw [← hs.after,← hs.after] at ha hb
  have h₁ : flatTime F e 1 = flatTime H e 0 := by
    change hitPair F (pos e 1) (prior F 0 0) (flatTime F e 0) = tick H 0 _
    unfold hitPair tick
    rw [hp,hk,hj,← hs.after,← hs.after,ha,hb]
  have h₂ : flat F e 0 := by
    refine ⟨show flatTime F e 0 < flatTime F e 1 by rw [h₁]; exact hlt,?_⟩
    rw [hp,hk,hj,← hs.after,← hs.after,ha,hb]
    exact hh.diff
  intro h
  apply flat_finite hf he
  apply mark_skip h h₂
  intro n
  unfold flat single hitPair
  rw [pos_next e (n+1),hp, hs.flat_time hp h₁ n]
  simp only [hs.after,show pos e (n+1)+1+e = pos e (n+1)+e+1 by omega]

theorem tied_counts (hf : Fair F) (hg : Fair H) (hs : Shift F H e)
    (he : e = 1 ∨ e = -1) (hv : Vertex F 0 0) (hh : Vertex H 0 0)
    (hk : shared F 0 0 = shared H 0 0)
    (ho : orient F 0 (prior F 0 0) = orient H 0 (prior H 0 0))
    (hm : ∀ d, d = 1 ∨ d = -1 → mark (flat F d) = mark (flat H d)) : False := by
  obtain ⟨_,_,_,hd⟩ := hs.shared_date he hk.le
  have hp : prior F 0 0 = prior H 0 0 := by unfold prior; rw [hd _ le_rfl,hk]
  rcases lt_trichotomy (tick F 0 (prior F 0 0)) (tick H 0 (prior H 0 0)) with ha|ha|ha
  · exact flat_ne hf hs he hh hp ha (hm e he)
  · have hne := hv.diff
    have hne' := hh.diff
    simp only [orient,decide_eq_decide] at ho
    unfold tick at ha
    rw [← hp] at hne' ho ha
    rcases he with rfl|rfl
    · rw [hs.after 0] at hne' ho ha
      omega
    · rw [hs.after (0+1),show (0:ℤ)+1+-1 = 0 by decide] at hne' ho ha
      omega
  · exact flat_ne hg hs.swap (by omega) hv hp.symm ha (hm (-e) (by omega)).symm

theorem BField.flatTime {F : X → Field} (hf : BField F) (e n) :
    Measurable (fun x => Clock.flatTime (F x) e n) := by
  induction n with
  | zero => exact hf.tick 0 (hf.prior 0 0)
  | succ n ih =>
    have ha := count_map ih (fun t => t-1)
    exact count_map₂ (hf.after₂ _ (hf.prior 0 0) ha)
      (hf.after₂ _ (hf.prior 0 0) ha) min

theorem BField.flat {F : X → Field} (hf : BField F) (e) :
    Measurable (fun x => mark (Clock.flat (F x) e)) := by
  apply mark_meas
  intro n
  have ha := count_map (hf.flatTime e n) (fun t => t-1)
  exact (BM.test₂ (hf.flatTime e n) (hf.flatTime e (n+1)) (· < ·)).conj
    (BM.eq (hf.after₂ _ (hf.prior 0 0) ha) (hf.after₂ _ (hf.prior 0 0) ha)).neg

end SolvableHyperfinite.Clock
