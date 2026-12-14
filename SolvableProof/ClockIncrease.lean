import SolvableProof.ClockFrame

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

variable {F H : Field} {e j : ℤ} {h k : ℕ}

theorem Shift.vertex (hs : Shift F H e) (j h) : Vertex H j h ↔ Vertex F (j+e) h := by
  simp only [Vertex, hs.date, show j+1+e = j+e+1 by omega]

theorem Shift.count (hs : Shift F H e) (j h) : shared H j h = shared F (j+e) h := by
  simp only [shared, hs.date, show j+1+e = j+e+1 by omega]

theorem Shift.append (hs : Shift F H e) (j x) : extend H j x = extend F (j+e) x := by
  simp only [extend,hs.count, hs.date]

theorem Shift.first_step (hs : Shift F H e) (he : e = 1 ∨ e = -1) (hh : Vertex H 0 0)
    (hk : shared F 0 0 < shared H 0 0) :
    rising F e 0 ∧ frame F e 1 = frame H e 0 := by
  obtain ⟨_,_,_,hd⟩ := hs.shared_date he hk.le
  have ht : (frame F e 0).last = Clock.date H 0 0 (shared F 0 0) := hd _ le_rfl
  obtain ⟨hv,hc,_⟩ := hh.suffix hk.le
  have hp : pos e (0+1) = 0+e := by simp [pos]
  constructor
  · unfold rising
    rw [hp,← hs.vertex,← hs.count,ht,hc]
    exact ⟨hv, by omega⟩
  · change extend F (pos e (0+1)) (frame F e 0) = _
    rw [hp,← hs.append]
    unfold extend
    rw [ht,hc]
    simp only [frame]
    rw [show shared F 0 0 + (shared H 0 0-shared F 0 0) = shared H 0 0 by omega]
    congr 1
    funext i
    change (if i ≤ shared F 0 0 then Clock.date F 0 0 i else Clock.date H 0 (Clock.date H 0 0 (shared F 0 0)) (i-shared F 0 0)) = Clock.date H 0 0 i
    by_cases hi : i ≤ shared F 0 0
    · rw [if_pos hi, hd i hi]
    · simp only [if_neg hi]
      rw [← date_add,show shared F 0 0 + (i-shared F 0 0) = i by omega]

theorem Shift.frame_eq (hs : Shift F H e) (h₀ : frame F e 1 = frame H e 0)
    (n : ℕ) : frame F e (n+1) = frame H e n := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    change extend F (pos e (n+1+1)) (frame F e (n+1)) =
      extend H (pos e (n+1)) (frame H e n)
    rw [pos_next e (n+1), ih, hs.append]

theorem Shift.infinite (hs : Shift F H e) (he : e = 1 ∨ e = -1) (hh : Vertex H 0 0)
    (hk : shared F 0 0 < shared H 0 0)
    (hm : mark (rising F e) = mark (rising H e)) :
    (∀ i, rising F e i) ∧ (∀ i, rising H e i) ∧ ∀ k, day F e k = day H e k := by
  obtain ⟨h₀,h₁⟩ := hs.first_step he hh hk
  have hF := mark_skip hm h₀ (by
    intro n
    unfold rising
    rw [pos_next e (n+1),hs.frame_eq h₁ n, hs.vertex, hs.count])
  have hH := (mark_all hm).mp hF
  refine ⟨hF,hH,fun k => ?_⟩
  have hl := frame_len (n := k) (fun i _ => hH i)
  rw [day_eq hF (n := k+1) (k := k) (by rw [hs.frame_eq h₁]; exact hl),hs.frame_eq h₁]
  rfl

theorem increase_ne (hs : Shift F H e) (he : e = 1 ∨ e = -1)
    (hv : Vertex F 0 0) (hh : Vertex H 0 0) (hk : shared F 0 0 < shared H 0 0) :
    risingColor F e ≠ risingColor H e := by
  intro eq
  have hm : mark (rising F e) = mark (rising H e) := congrArg Prod.fst eq
  obtain ⟨hF,hH,hd⟩ := hs.infinite he hh hk hm
  simp only [risingColor,if_pos hF,if_pos hH,Prod.mk.injEq] at eq
  have ha : Overlap.Aligned (letters F e) (letters H e) e := by
    intro k a b h _ _
    simp only [letters,h,hs.after,hd]
  apply Overlap.color_ne ha he _ eq.2
  refine ⟨shared F 0 0,?_⟩
  have hl : day F e (shared F 0 0) = prior F 0 0 := day_eq hF (n := 0) le_rfl
  have hu : day F e (shared F 0 0+1) = date H 0 0 (shared F 0 0+1) :=
    (hd _).trans (day_eq hH (n := 0) hk)
  have hc : date H 0 0 (shared F 0 0) = prior F 0 0 :=
    (day_eq hH (n := 0) hk.le).symm.trans ((hd _).symm.trans hl)
  have hx := hv.diff
  unfold Overlap.Change letters
  rw [hl,hu]
  rcases he with rfl|rfl
  · rw [date,hc,hs.after 0,if_pos rfl,if_neg hx]
    decide
  · rw [shared_eq (j := 0) hk,date,← shared_eq hk.le,hc,hs.after (0+1),
      show (0:ℤ)+1+-1 = 0 by decide,if_pos rfl,if_neg (Ne.symm hx)]
    decide

end SolvableHyperfinite.Clock
