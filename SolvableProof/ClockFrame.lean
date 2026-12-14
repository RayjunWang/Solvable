import SolvableProof.ClockEqual

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

/-- A finite history with a provisional continuation. Only its first 'len'
dates are retained during extension. -/
structure Frame where
  len : ℕ
  value : ℕ → ℕ

def Frame.last (x : Frame) := x.value x.len

def extend (F : Field) (j : ℤ) (x : Frame) : Frame :=
  ⟨x.len + shared F j x.last, fun i =>
    if i ≤ x.len then x.value i else date F j x.last (i-x.len)⟩

def frame (F : Field) (e : ℤ) : ℕ → Frame
  | 0 => ⟨shared F 0 0, date F 0 0⟩
  | n+1 => extend F (pos e (n+1)) (frame F e n)

def rising (F : Field) (e : ℤ) (n : ℕ) :=
  Vertex F (pos e (n+1)) (frame F e n).last ∧
  0 < shared F (pos e (n+1)) (frame F e n).last

def day (F : Field) (e : ℤ) (k : ℕ) := (frame F e k).value k
def letters (F : Field) (e : ℤ) : Overlap.Rows 2 := fun k r =>
  if after F r (day F e k) (day F e k) = day F e (k+1) then 1 else 0

def risingColor (F : Field) (e : ℤ) : (Bool × Bool) × Overlap.Ink 2 :=
  (mark (rising F e), if ∀ n, rising F e n then Overlap.color (letters F e)
    else (false,0,false,false,0))

variable {F H : Field} {e r j : ℤ} {h k n : ℕ}

theorem extend_eq (F : Field) (j : ℤ) (x : Frame) (n : ℕ) :
    (extend F j x).value (x.len+n) = date F j x.last n := by
  cases n with
  | zero => simp [extend,date,Frame.last]
  | succ n => simp [extend]

theorem extend_last (F : Field) (j : ℤ) (x : Frame) :
    (extend F j x).last = prior F j x.last := extend_eq _ _ _ _

theorem frame_len (hp : Past (rising F e) n) : n ≤ (frame F e n).len := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ha := ih (fun _ h => hp _ (by omega))
    have hb := (hp n (by omega)).2
    change n+1 ≤ (frame F e n).len + shared F (pos e (n+1)) (frame F e n).last
    omega

theorem frame_le (F : Field) (e : ℤ) {n m : ℕ} (hn : n ≤ m) :
    (frame F e n).len ≤ (frame F e m).len := by
  induction m,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (Nat.le_add_right _ _)

theorem frame_keep (F : Field) (e : ℤ) {n m k : ℕ} (hn : n ≤ m)
    (hk : k ≤ (frame F e n).len) :
    (frame F e m).value k = (frame F e n).value k := by
  induction m,hn using Nat.le_induction with
  | base => exact rfl
  | succ m hm ih =>
    have hl := hk.trans (frame_le F e hm)
    simp only [frame,extend,if_pos hl,ih]

theorem day_eq (ha : ∀ i, rising F e i) (hk : k ≤ (frame F e n).len) :
    day F e k = (frame F e n).value k := by
  unfold day
  rcases le_total n k with h|h
  · exact frame_keep _ _ h hk
  · exact (frame_keep _ _ h (frame_len fun i _ => ha i)).symm

structure Sound (A : Access F H) (x : Frame) : Prop where
  low : ∀ k, k ≤ x.len → k ≤ x.value k
  used : ∀ k, k ≤ x.len → A.seen (x.value k) (x.value k)

theorem Sound.advance {A : Access F H} {x : Frame} (hx : Sound A x) (hf : Fair F)
    (hr : |j|+1 ≤ 10*((x.last:ℤ)+1)) :
    extend F j x = extend H j x ∧ Sound A (extend F j x) := by
  have ht := A.tracks hf (h := x.last) (hx.used _ le_rfl) (r := j) (by omega)
  have hc := A.compare hf (h := x.last) (hx.used _ le_rfl) hr
  constructor
  · unfold extend
    simp only [hc.len, fun k => (ht k).eq]
  · constructor
    · intro k hk
      by_cases he : k ≤ x.len
      · simp only [extend, if_pos he]
        exact hx.low _ he
      simp only [extend, if_neg he]
      have hv : x.len ≤ x.last := hx.low _ le_rfl
      have := hf.lower j x.last (k-x.len)
      omega
    · intro k hk
      by_cases he : k ≤ x.len
      · simp only [extend, if_pos he]
        exact hx.used _ he
      simp only [extend, if_neg he]
      exact (ht _).used

theorem Access.frames (A : Access F H) (hf : Fair F) (he : e = 1 ∨ e = -1)
    (hp : Past (rising F e) n) :
    frame F e n = frame H e n ∧ Sound A (frame F e n) := by
  induction n with
  | zero =>
    have ht := A.tracks hf A.start (r := 0) (by decide)
    have hc := A.compare hf A.start (j := 0) (by decide)
    refine ⟨?_,fun k _ => by simpa only [zero_add,frame] using hf.lower 0 0 k,
      fun k _ => (ht k).used⟩
    simp only [frame,hc.len,funext fun k => (ht k).eq]
  | succ n ih =>
    have hg : Past (rising F e) n := fun i hi => hp i (by omega)
    obtain ⟨eq,hx⟩ := ih hg
    have hu : n ≤ (frame F e n).last := (frame_len hg).trans (hx.low _ le_rfl)
    simp only [frame,← eq]
    exact hx.advance hf (by rw [pos_bound he]; omega)

theorem Access.rise_eq (A : Access F H) (hf : Fair F) (he : e = 1 ∨ e = -1) :
    risingColor F e = risingColor H e := by
  have hm : mark (rising F e) = mark (rising H e) := by
    apply mark_congr
    intro n hp
    obtain ⟨eq,hx⟩ := A.frames hf he hp
    have hu : n ≤ (frame F e n).last := (frame_len hp).trans (hx.low _ le_rfl)
    have hc := A.compare hf (h := (frame F e n).last) (hx.used _ le_rfl)
      (j := pos e (n+1)) (by rw [pos_bound he]; omega)
    unfold rising
    rw [← eq, hc.vert, hc.len]
  simp only [risingColor,hm, ← mark_all hm]
  split
  · rename_i ha
    have hd (n : ℕ) : day F e n = day H e n := by
      unfold day
      rw [(A.frames hf he (n := n) fun i _ => ha i).1]
    apply congrArg (Prod.mk _)
    apply Overlap.color_congr
    intro k a b h hab _
    have hk := frame_len (n := k) (fun i _ => ha i)
    have hx := (A.frames hf he (n := k) fun i _ => ha i).2
    have hl : k ≤ day F e k := hx.low _ hk
    have hu : A.seen (day F e k) (day F e k) := hx.used _ hk
    have hr := A.future (r := a) hu (by omega) le_rfl
    simp only [letters,← hd,hr,show b = a by omega]
  · rfl

end SolvableHyperfinite.Clock
