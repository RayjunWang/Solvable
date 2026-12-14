import SolvableProof.ClockColors
import SolvableProof.Strip

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

abbrev Table (m : ℕ → ℕ) := (h : ℕ) → ℕ → Strip.Line (m h)
abbrev Reading := (ℕ → ℕ) × (ℕ → ℕ)
abbrev Color := TestColor × Overlap.Ink 16
variable {m : ℕ → ℕ}

def BTable (W : X → Table m) := ∀ h t r, Measurable (fun x => W x h t r)

def rows (F : Field) (W : Table m) : Overlap.Rows 16 := fun k =>
  (Strip.code (m (date F 0 0 k))).f (W (date F 0 0 k) (date F 0 0 (k+1)))

def reading (F : Field) (W : Table m) : Reading :=
  (date F 0 0,fun k => (W (date F 0 0 k) (date F 0 0 (k+1)) 0).val)

def color (F : Field) (W : Table m) : Color :=
  (testColor F, Overlap.color (rows F W))

theorem reading_meas {F : X → Field} {W : X → Table m} (hf : BField F) (hw : BTable W) :
    Measurable (fun x => reading (F x) (W x)) := by
  refine (measurable_pi_lambda _ (hf.date 0 0)).prodMk (measurable_pi_lambda _ fun k => ?_)
  exact pick_meas (g := fun x a => (W x a.1 a.2 0).val)
    ((hf.date 0 0 k).prodMk (hf.date 0 0 (k+1))) (fun a => count_map (hw _ _ _) Fin.val)

theorem color_meas {F : X → Field} {W : X → Table m} (hf : BField F) (hw : BTable W) :
    Measurable (fun x => color (F x) (W x)) := by
  have hrow : Overlap.BRows (fun x => rows (F x) (W x)) := by
    intro k r
    exact pick_meas (g := fun x a => (Strip.code (m a.1)).f (W x a.1 a.2) r)
      ((hf.date 0 0 k).prodMk (hf.date 0 0 (k+1))) (fun a =>
        (Strip.code (m a.1)).measurable (q := fun x => W x a.1 a.2) (hw a.1 a.2) r)
  exact hf.color.prodMk hrow.color

variable {F H : Field} {W W' : Table m}

theorem reading_eq (hf : Fair F) (hh : Fair H) (hs : Shift F H 1)
    (hw : ∀ h t r, W' h t r = W h t (r+1)) (he : color F W = color H W') :
    reading F W = reading H W' := by
  have hd := clock_eq hf hh hs (congrArg Prod.fst he)
  have ha : Overlap.Aligned (rows F W) (rows H W') 1 := by
    intro k a b hab _ _
    unfold rows
    rw [← hd k,← hd (k+1)]
    apply Strip.Code.agree
    intro n _
    rw [hw,show a+n = b+n+1 by omega]
  have hn : ¬Overlap.Active (rows F W) := fun h =>
    Overlap.color_ne ha (Or.inl rfl) h (congrArg Prod.snd he)
  apply Prod.ext (funext hd)
  funext k
  simp only [reading]
  rw [← hd k,← hd (k+1),hw]
  apply congrArg Fin.val
  by_contra h
  exact hn ⟨k,(Strip.code _).keep _ 0 h⟩

/-- Availability of entire data words in a slightly wider window at each date. -/
def Available (A : Access F H) (W W' : Table m) :=
  ∀ h t, A.seen h h → h < t → F 0 h t → ∀ r : ℤ,
    |r| ≤ 10*((h:ℤ)+1) + (Strip.radius (m h) : ℤ) → W h t r = W' h t r

theorem transfer (A : Access F H) (hf : Fair F) (ha : Available A W W') :
    reading F W = reading H W' ∧ color F W = color H W' := by
  have hd := A.tracks hf A.start (r := 0) (by decide)
  have hw (k : ℕ) := ha (date F 0 0 k) (date F 0 0 (k+1)) (hd k).used
    (hf.hit _ _ _).1 (hf.hit _ _ _).2
  constructor
  · apply Prod.ext (funext fun k => (hd k).eq)
    funext k
    simp only [reading]
    rw [← (hd k).eq,← (hd (k+1)).eq]
    exact congrArg Fin.val (hw k 0 (by simp; omega))
  · refine Prod.ext (A.color_eq hf) (Overlap.color_congr ?_)
    intro k a b hab hl _
    have hk := hf.lower 0 0 k
    unfold rows
    rw [← (hd k).eq,← (hd (k+1)).eq,show b = a by omega]
    apply Strip.Code.agree
    intro n hn
    apply hw
    rw [abs_le] at hl ⊢
    omega

end SolvableHyperfinite.Clock
