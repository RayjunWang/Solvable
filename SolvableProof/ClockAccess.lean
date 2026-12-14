import SolvableProof.Clock

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

variable {F H : Field} {h v b k : ℕ} {r j : ℤ}

/-- An entire suffix with the indicated history can be compared. -/
structure Tracks (A : Access F H) (r : ℤ) (h : ℕ) (k : ℕ) : Prop where
  eq : date F r h k = date H r h k
  used : A.seen (date F r h k) (date F r h k)

theorem Access.future (A : Access F H) (hv : A.seen h v)
    (hr : |r| ≤ 10*((v:ℤ)+1)) (hb : v ≤ b) :
    after F r h b = after H r h b := by
  apply congrArg first
  funext t
  exact propext (and_congr_right (fun ht => A.test hv hr (lt_of_le_of_lt hb ht)))

theorem Access.tracks (A : Access F H) (hf : Fair F) (hv : A.seen h h)
    (hr : |r| ≤ 10*((h:ℤ)+1)) (k : ℕ) : Tracks A r h k := by
  induction k with
  | zero => exact ⟨rfl,hv⟩
  | succ k ih =>
    have ht := hf.hit r (date F r h k) (date F r h k)
    have hl := hf.lower r h k
    have hr' : |r| ≤ 10*((date F r h k:ℤ)+1) := by omega
    refine ⟨?_,(A.grow ih.used hr' ht.1 ht.2).1⟩
    simp only [date, ← ih.eq]
    exact A.future ih.used hr' le_rfl

structure Compare (A : Access F H) (j : ℤ) (h : ℕ) : Prop where
  vert : Vertex F j h ↔ Vertex H j h
  len : shared F j h = shared H j h
  last : prior F j h = prior H j h
  seen : A.seen (prior F j h) (prior F j h)
  dir : orient F j (prior F j h) = orient H j (prior H j h)
  whenEq : tick F j (prior F j h) = tick H j (prior H j h)

theorem Access.compare (A : Access F H) (hf : Fair F) (hv : A.seen h h)
    (hr : |j|+1 ≤ 10*((h:ℤ)+1)) : Compare A j h := by
  have hl := A.tracks hf hv (r := j) (by omega)
  have hu := A.tracks hf hv (r := j+1) (by have := abs_le.mp (show |j| ≤ 10*((h:ℤ)+1)-1 by omega); rw [abs_le]; omega)
  have hd : (fun k => date F j h (k+1) ≠ date F (j+1) h (k+1)) =
      (fun k => date H j h (k+1) ≠ date H (j+1) h (k+1)) := by
    funext k
    rw [(hl _).eq,(hu _).eq]
  have hk : shared F j h = shared H j h := congrArg first hd
  have he : prior F j h = prior H j h := by unfold prior; rw [(hl _).eq,hk]
  have hs : A.seen (prior F j h) (prior F j h) := (hl (shared F j h)).used
  have hb : h + shared F j h ≤ prior F j h := hf.lower _ _ _
  have ha := A.future (r := j) (v := prior F j h) hs (by omega) le_rfl
  have hc := A.future (r := j+1) (v := prior F j h) hs
    (by have := abs_le.mp (show |j| ≤ 10*((h:ℤ)+1)-1 by omega); rw [abs_le]; omega) le_rfl
  exact ⟨iff_of_eq (congrArg Exists hd),hk,he,hs,by unfold orient; rw [← he,ha,hc],
    by unfold tick; rw [← he,ha,hc]⟩

end SolvableHyperfinite.Clock
