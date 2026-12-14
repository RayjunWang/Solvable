import SolvableProof.Borel
import MetabelianProof.PaletteGraph
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Overlap
open scoped Classical

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {p : ℕ}


abbrev Rows (p : ℕ) := ℕ → ℤ → Fin p

/-- Allowed translations between two systems of rows. -/
def Aligned (w w' : Rows p) (δ : ℤ) : Prop :=
  ∀ k : ℕ, ∀ a b : ℤ, a = b+δ → |a| ≤ 5*((k:ℤ)+1) → |b| ≤ 5*((k:ℤ)+1) →
    w k a = w' k b

def Change (w : Rows p) (k : ℕ) (j : ℤ) := w k j ≠ w k (j+1)

def Visible (w : Rows p) (k : ℕ) (r : ℤ) :=
  ∃ j, |j-r| ≤ (k:ℤ)+1 ∧ Change w k j

def rank (w : Rows p) (r : ℤ) (a : ℕ) :=
  first (fun k => a ≤ k ∧ Visible w k r)

def step (i : Fin 2) : ℤ := if i.val = 0 then 1 else -1

theorem steps (i : Fin 2) : step i = 1 ∨ step i = -1 := by
  unfold step
  split <;> simp

theorem step_exists {δ : ℤ} (h : δ = 1 ∨ δ = -1) : ∃ i, step i = δ := by
  rcases h with rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

/-- Color a finite truncation of the visibility tree from the leaves up. -/
def paint (w : Rows p) : ℕ → ℤ → ℕ → Fin 3
  | 0, _, _ => 0
  | d+1, r, a =>
    let k := rank w r a
    freshColor (d := 2) fun i =>
      if Visible w k (r+step i) then 0 else paint w d (r+step i) (k+1)

variable {w w' : Rows p} {δ r r' : ℤ} {a b k l K : ℕ}

theorem Aligned.swap (h : Aligned w w' δ) : Aligned w' w (-δ) :=
  fun k a b e ha hb => (h k _ _ (by (simp only [abs_le] at * <;> omega)) hb ha).symm

theorem Aligned.change (h : Aligned w w' δ) (k : ℕ)
    (hr : r = r'+δ) (ha : |r| ≤ 3*((k:ℤ)+1)) (hb : |r'| ≤ 3*((k:ℤ)+1)) :
    Change w k r ↔ Change w' k r' := by
  unfold Change
  rw [h k r r' hr (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)), h k (r+1) (r'+1) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))]

theorem Aligned.visible (h : Aligned w w' δ) (k : ℕ)
    (hr : r = r'+δ) (ha : |r| ≤ (k:ℤ)+1) (hb : |r'| ≤ (k:ℤ)+1) :
    Visible w k r ↔ Visible w' k r' := by
  constructor
  · rintro ⟨j,hj,hc⟩
    exact ⟨j-δ,by (simp only [abs_le] at * <;> omega),(h.change k (show j = j-δ+δ by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))).mp hc⟩
  · rintro ⟨j,hj,hc⟩
    exact ⟨j+δ,by (simp only [abs_le] at * <;> omega),(h.change k rfl (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))).mpr hc⟩

theorem Aligned.same_rank (h : Aligned w w' δ) (hr : r = r'+δ)
    (ha : |r| ≤ (a:ℤ)+1) (hb : |r'| ≤ (a:ℤ)+1) : rank w r a = rank w' r' a := by
  apply congrArg first
  funext k
  exact propext (and_congr_right fun hk => h.visible k hr (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)))

theorem anchored (hw : Change w K 0) (ha : a ≤ K) (hr : |r| ≤ (a:ℤ)) :
    a ≤ rank w r a ∧ rank w r a ≤ K ∧ Visible w (rank w r a) r := by
  have h : a ≤ K ∧ Visible w K r := ⟨ha,0,by (simp only [abs_le] at * <;> omega),hw⟩
  have he := first_spec (p := fun k => a ≤ k ∧ Visible w k r) ⟨K,h⟩
  exact ⟨he.1,first_le (p := fun k => a ≤ k ∧ Visible w k r) h,he.2⟩

theorem paint_stable (hw : Change w K 0) (ha : a ≤ K) (hr : |r| ≤ (a:ℤ))
    (d e : ℕ) (hd : K < a+d) (he : K < a+e) :
    paint w d r a = paint w e r a := by
  induction d generalizing r a e with
  | zero => (simp only [abs_le] at * <;> omega)
  | succ d ih =>
    cases e with
    | zero => (simp only [abs_le] at * <;> omega)
    | succ e =>
      obtain ⟨h₁,h₂,_⟩ := anchored hw ha hr
      simp only [paint]
      apply congrArg freshColor
      funext i
      split
      · rfl
      · rename_i hn
        have hl : rank w r a < K := by
          by_contra! h
          have heq := le_antisymm h₂ h
          apply hn
          rw [heq]
          exact ⟨0,by rcases steps i with H|H <;> (simp only [abs_le] at * <;> omega), hw⟩
        exact ih (by (simp only [abs_le] at * <;> omega)) (by rcases steps i with H|H <;> (simp only [abs_le] at * <;> omega)) e (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))

theorem paint_equal (h : Aligned w w' δ) (hr : r = r'+δ)
    (hw : Change w K 0) {K' : ℕ} (hw' : Change w' K' 0)
    (ha : a ≤ K) (hb : b ≤ K') (hx : |r| ≤ (a:ℤ)) (hy : |r'| ≤ (b:ℤ))
    (hk : rank w r a = rank w' r' b) (n : ℕ) :
    paint w n r a = paint w' n r' b := by
  induction n generalizing r r' a b with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hl,hu,_⟩ := anchored hw ha hx
    obtain ⟨hl',hu',_⟩ := anchored hw' hb hy
    simp only [paint,hk]
    apply congrArg freshColor
    funext i
    have he : r+step i = r'+step i+δ := by (simp only [abs_le] at * <;> omega)
    have hx' : |r+step i| ≤ (rank w' r' b : ℤ)+1 := by rcases steps i with H|H <;> (simp only [abs_le] at * <;> omega)
    have hy' : |r'+step i| ≤ (rank w' r' b : ℤ)+1 := by rcases steps i with H|H <;> (simp only [abs_le] at * <;> omega)
    have hv := h.visible _ he hx' hy'
    by_cases v : Visible w (rank w' r' b) (r+step i)
    · rw [if_pos v,if_pos (hv.mp v)]
    · rw [if_neg v,if_neg (mt hv.mpr v)]
      have hne : rank w' r' b ≠ K := by
        intro en
        apply v
        rw [en]
        exact ⟨0,by (simp only [abs_le] at * <;> omega),hw⟩
      have hne' : rank w' r' b ≠ K' := by
        intro en
        apply v
        apply hv.mpr
        rw [en]
        exact ⟨0,by (simp only [abs_le] at * <;> omega),hw'⟩
      exact ih he (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))
        (h.same_rank he (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)))

end SolvableHyperfinite.Overlap
