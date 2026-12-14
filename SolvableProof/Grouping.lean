import SolvableProof.Runs

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

def W (i : Bool) (p : ℕ) := (R.day p).B.W i
def bit (i : Bool) (p : ℕ) := (R.day p).E.hit i

theorem nest (i : Bool) (h : p ≤ q) : (R.W i p).nest (R.W i q) := by
  induction q, h using Nat.le_induction with
  | base => exact Part.nest.refl _
  | succ q _ ih => exact fun _ _ he => (R.step q).shift.nest i (ih he)

theorem stable (h : R.W i p α β) (hle : p < q) : R.bit i q α ↔ R.bit i q β := by
  cases q with
  | zero => omega
  | succ q =>
    have he := R.nest i (Nat.le_of_lt_succ hle) h
    exact ⟨(R.step q).shift.keep i he,(R.step q).shift.keep i ((R.W i q).rev he)⟩

theorem lifted (hp : 0 < p) (e : D.J p x g y) (hu : u ∈ C.addr p) (hv : u * π g ∈ C.addr p)
    (h : (∃ w, R.bit i p (x,w)) ∨ (∃ w, R.bit i p (y,w))) :
    R.W i p (x,u*π g) (y,u) := by
  cases p with
  | zero => omega
  | succ p =>
    rcases h with ⟨w,h⟩|⟨w,h⟩
    · exact (R.step p).shift.lift i h e hu hv
    have ht := (R.step p).shift.lift i (u := u*π g) h e.rev hv (by simpa)
    apply (R.W i _).rev
    simpa only [W,map_inv,mul_inv_cancel_right] using ht

/-- The tests are supplied after constructing the permanent equivalences. -/
structure Entries (i : Bool) where
  val : ℕ → ℕ → X × J → Prop
  bm : ∀ p j, BM (val p j)
  same : ∀ p j ⦃α β⦄, R.W i p α β → val p j α → val p j β

def chunk (k s p : ℕ) := k*s < p ∧ p ≤ k*(s+1)

theorem chunk_gt (h : chunk k s p) : s < p := by
  have h₀ : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp [chunk] at h; omega)
  exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right s h₀) h.1

theorem chunk_lt (h : chunk k s p) (h' : chunk k t q) (hst : s < t) : p < q :=
  lt_of_le_of_lt (h.2.trans (Nat.mul_le_mul_left k hst)) h'.1

def lit (i : Bool) (k s : ℕ) (α : X × J) :=
  ∃ p, chunk k s p ∧ R.bit i p α

theorem bm_lit (i k s) : BM (R.lit i k s) :=
  BM.ex (fun p => (BM.const _).conj ((R.day p).E.bm i))

def written (e : R.Entries i) (k s j : ℕ) (α : X × J) :=
  ∃ p, chunk k s p ∧ R.bit i p α ∧ e.val p j α

theorem bm_written (e : R.Entries i) (k s j) : BM (R.written e k s j) :=
  BM.ex (fun p => (BM.const _).conj (((R.day p).E.bm i).conj (e.bm p j)))

def log (e : R.Entries i) (k : ℕ) : Log J (X × J) where
  L := C.L
  bit α s
    | 0 => decide (R.lit i k s α)
    | j+1 => decide (R.written e k s j α)
  borel := by
    intro s j
    cases j with
    | zero => exact (R.bm_lit _ _ _).bool
    | succ j => exact (R.bm_written e _ _ _).bool
  default := by
    rintro α s h (_|j)
    · exact Bool.eq_false_iff.mpr h
    · apply decide_eq_false
      rintro ⟨p,hp,hb,_⟩
      exact h (decide_eq_true (show R.lit i k s α from ⟨p,hp,hb⟩))

theorem lit_iff (e : R.Entries i) : (R.log e k).onAt α s ↔ R.lit i k s α :=
  decide_eq_true_iff

theorem written_iff (e : R.Entries i) (j) :
    (R.log e k).bit α s (j+1) = true ↔ R.written e k s j α := decide_eq_true_iff

theorem permanent (e : R.Entries i) (h : R.W i p α β)
    (hp : p ≤ k*s) (j : ℕ) : (R.log e k).bit α s j = (R.log e k).bit β s j := by
  have move {x y : X × J} (hh : R.W i p x y) (j : ℕ) :
      (R.log e k).bit x s j = true → (R.log e k).bit y s j = true := by
    cases j with
    | zero =>
      intro hx
      obtain ⟨q,hq,hb⟩ := (R.lit_iff e).mp hx
      exact (R.lit_iff e).mpr ⟨q,hq,(R.stable hh (hp.trans_lt hq.1)).mp hb⟩
    | succ j =>
      rw [R.written_iff,R.written_iff]
      rintro ⟨q,hq,hb,he⟩
      have h' := hp.trans_lt hq.1
      exact ⟨q,hq,(R.stable hh h').mp hb,e.same _ _ (R.nest _ h'.le hh) he⟩
  exact Bool.eq_iff_iff.mpr ⟨move h j,move ((R.W i p).rev h) j⟩

end Run

end Parallel
end SolvableHyperfinite
