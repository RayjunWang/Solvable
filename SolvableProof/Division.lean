import SolvableProof.DivisionLayer
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

namespace Division

variable [MeasurableEq X] {q : ℕ}

/-- The number of labels separating a fixed pair. -/
def score (R : Fin n → Part A) (x y : X) : ℕ :=
  ∑ i, if R i x y then 0 else 1

theorem score_card (R : Fin n → Part A) (x y : X) :
    score R x y = Fintype.card {i // ¬R i x y} := by
  rw [Fintype.card_subtype]
  calc
    _ = ∑ i, if ¬R i x y then (1:ℕ) else 0 := by simp [score]
    _ = _ := by rw [Finset.sum_boole]; simp

theorem Round.score_le (L : Round A n q) (hx : L.source.dom x) (hy : L.source.dom y)
    (e : L.T x y) :
    (if L.out 0 x y then 0 else 1) + score (fun i : Fin q => L.out i.succ) x y ≤
      score L.input x y := by
  have h : score L.out x y ≤ score L.input x y := by
    rw [score_card,score_card]
    let I := {j : Fin (q+1) // ¬L.out j x y}
    choose f hf using fun j : I => L.charged hx hy j.property
    let g : I → {i // ¬L.input i x y} := fun j => ⟨f j,L.incoming (hf j)⟩
    apply Fintype.card_le_of_injective g
    intro a b he
    have ha : f a = f b := congrArg Subtype.val he
    have hc := hf a
    rw [ha] at hc
    exact Subtype.ext (L.one_charge e hc (hf b))
  unfold score at *
  rwa [Fin.sum_univ_succ] at h

/-- All decisions, including the next stage's number of incoming partitions,
may be specified in advance using upper bounds. -/
structure Plan (A : Ambient X) (k : ℕ → ℕ) [MeasurableEq X] where
  B : ℕ → Test A
  T : ℕ → Test A
  families : ∀ n, Batch A (k n)
  old : ∀ n, B n ≤ T n
  diameter : ∀ n, ((T n).power (2*k (n+1)+2)).via (families n).test ≤ B (n+1)
  apart : ∀ n, (families n).Apart ((T n).power (4*k (n+1)+4)).rel

namespace Plan

variable {k : ℕ → ℕ} (P : Plan A k)

def Input (n : ℕ) := {f : Fin (k n) → Part A // ∀ i, (f i).test ≤ P.B n}

def make (n : ℕ) (I : P.Input n) : Round A (k n) (k (n+1)) where
  T := P.T n
  input := I.val
  leT i := le_trans (I.property i) (P.old n)
  source := P.families n
  sep := P.apart n

def wire : ∀ n, P.Input n
  | 0 => ⟨fun _ => Part.diag A,fun _ _ _ h => by
      change _ = _ at h
      rw [h]; exact (P.B _).self _⟩
  | n+1 => ⟨fun i => (P.make n (wire n)).out i.succ,
      fun i => le_trans ((P.make n (wire n)).out_le i.succ) (P.diameter n)⟩

def round (n : ℕ) := P.make n (P.wire n)
def output (n : ℕ) := (P.round n).out 0

theorem output_le (n : ℕ) : (P.output n).test ≤ P.B (n+1) :=
  le_trans ((P.round n).out_le 0) (P.diameter n)

theorem count (hn : (P.families n).dom x) (hm : (P.families n).dom y) (e : P.T n x y) :
    (if P.output n x y then 0 else 1) + score (P.wire (n+1)).val x y ≤
      score (P.wire n).val x y := by
  rw [wire]
  exact (P.round n).score_le hn hm e

theorem eventual (h : ∃ m, ∀ n ≥ m,
    (P.families n).dom x ∧ (P.families n).dom y ∧ P.T n x y) :
    ∃ m, ∀ n ≥ m, P.output n x y := by
  obtain ⟨a,ha⟩ := h
  let s := fun n => score (P.wire n).val x y
  have he : ∃ i, ∃ n ≥ a, s n = i := ⟨s a,a,le_rfl,rfl⟩
  obtain ⟨b,hb,hmin⟩ := Nat.find_spec he
  have lower (n : ℕ) (hn : a ≤ n) : s b ≤ s n := by
    rw [hmin]
    exact Nat.find_min' he ⟨n,hn,rfl⟩
  have upper (n : ℕ) (hn : b ≤ n) : s n ≤ s b := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      obtain ⟨hx,hy,hxy⟩ := ha n (by omega)
      exact le_trans (le_trans (Nat.le_add_left _ _) (P.count hx hy hxy)) ih
  refine ⟨b,?_⟩
  intro n hn
  obtain ⟨hx,hy,hxy⟩ := ha n (by omega)
  by_contra h
  have hl : 1+s (n+1) ≤ s n := by simpa only [if_neg h] using P.count hx hy hxy
  have := lower (n+1) (by omega)
  have := upper n hn
  omega

end Plan
end Division

end SolvableHyperfinite
