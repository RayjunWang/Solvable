import SolvableProof.Key

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log

variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}
variable {K : Key}

abbrev Word (L : ProperIntegerLength G) (N h : ℕ) :=
  ↥(region L N h) → Fin (h+1) → Bool

def word (D : Log G X) (N h t : ℕ) (x : X) : Word D.L N h :=
  fun v j => D.bit (v.val • x) t j.val

def encoder (L : ProperIntegerLength G) (N h : ℕ) (hh : h ≠ 0) :
    Word L N h ≃ Fin (width L N h) :=
  Fintype.equivFinOfCardEq (by simp [width,hh,Word])

def glyph (D : Log G X) (N h t : ℕ) (x : X) : Fin (width D.L N h) :=
  if hh : h = 0 then ⟨0,by simp [width,hh]⟩ else encoder D.L N h hh (D.word N h t x)

theorem glyph_eq (hn : 1 ≤ N) (hh : h ≠ 0) :
    D.glyph N h t x = D.glyph N h t y ↔ D.Agree (8*N) x y h t := by
  rw [glyph,glyph,dif_neg hh,dif_neg hh,Equiv.apply_eq_iff_eq]
  constructor
  · intro e v hv j hj
    exact congrFun (congrFun e ⟨v,(mem_region hn).mpr hv⟩) ⟨j,by omega⟩
  · intro ha
    funext v j
    exact ha v.val ((mem_region hn).mp v.property) j.val (by omega)

theorem bm_glyph (D : Log G X) (N h t : ℕ) : Measurable (D.glyph N h t) := by
  unfold glyph
  by_cases hh : h = 0
  · simp only [hh,dif_pos rfl]
    exact measurable_const
  · have hw : Measurable (D.word N h t) :=
      measurable_pi_lambda _ fun v => measurable_pi_lambda _ fun j =>
        (D.borel _ _).comp (measurable_const_smul v.val)
    simp only [dif_neg hh]
    exact (measurable_of_countable _).comp hw

def table (D : Log G X) (K : Key) (s : G) (x : X) : Clock.Table (width D.L K.N) :=
  fun h t r => D.glyph K.N h t ((s^r) • x)

def read (D : Log G X) (K : Key) (x : X) :=
  Clock.reading (D.field K 1 x) (D.table K 1 x)

def paint (D : Log G X) (K : Key) (s : G) (x : X) :=
  Clock.color (D.field K s x) (D.table K s x)

theorem bm_table (D : Log G X) (K : Key) (s : G) :
    Clock.BTable (D.table K s) :=
  fun h t r => (D.bm_glyph _ _ _).comp (measurable_const_smul (s^r))

theorem bm_read [Countable G] (D : Log G X) (K : Key) :
    Measurable (D.read K) := Clock.reading_meas (D.bm_field K 1) (D.bm_table K 1)

theorem bm_paint [Countable G] (D : Log G X) (K : Key) (s : G) :
    Measurable (D.paint K s) := Clock.color_meas (D.bm_field K s) (D.bm_table K s)

theorem reading_root (D : Log G X) (K : Key) (s : G) (x : X) :
    Clock.reading (D.field K s x) (D.table K s x) = D.read K x := by
  unfold read Clock.reading
  refine Prod.ext (funext fun k => D.field_date K x s k) ?_
  funext k
  simp only [table, zpow_zero, one_smul]
  rw [field_date,field_date D K x s]
  rfl

theorem paint_eq (hr : D.Recurs x) (hp : D.paint K g x = D.paint K g (g • x)) :
    D.read K x = D.read K (g • x) := by
  rw [← reading_root _ _ g x,← reading_root _ _ g (g • x)]
  apply Clock.reading_eq (hr.fair K g) ((hr.shift g).fair K g) (D.field_shift K g x) _ hp
  intro h t r
  simp only [table, zpow_add,zpow_one,smul_smul]

theorem read_dates (he : D.read K x = D.read K y) :
    D.dates K x = D.dates K y := congrArg Prod.fst he

theorem read_hit (he : D.read K x = D.read K y) (k : ℕ) (hk : D.dates K x k ≠ 0) :
    D.Agree (8*K.N) x y (D.dates K x k) (D.dates K x (k+1)) := by
  have hc := congrFun (congrArg Prod.snd he) k
  change (D.glyph K.N (D.dates K x k) (D.dates K x (k+1)) ((1:G)^(0:ℤ) • x)).val =
    (D.glyph K.N (D.dates K y k) (D.dates K y (k+1)) ((1:G)^(0:ℤ) • y)).val at hc
  rw [← read_dates he, zpow_zero,one_smul,one_smul] at hc
  exact (glyph_eq K.pos hk).mp (Fin.ext hc)

theorem Recurs.incr (hr : D.Recurs x) (K : Key) : StrictMono (D.dates K x) :=
  (hr.fair K 1).incr _ _

theorem Recurs.at_date (hr : D.Recurs x) (K : Key) (k : ℕ) :
    D.Ask K x (D.dates K x k) (D.dates K x (k+1)) := by
  have hx : D.field K 1 x 0 (D.dates K x k) (D.dates K x (k+1)) :=
    ((hr.fair K 1).hit _ _ _).2
  rwa [field_root] at hx

theorem dates_le {k : ℕ} (ht : D.dates K x k < t) (ha : D.Ask K x (D.dates K x k) t) :
    D.dates K x (k+1) ≤ t :=
  Clock.after_le (F := D.field K 1 x) (r := 0) ht (by rwa [field_root])

end Log
end SolvableHyperfinite
