import SolvableProof.Readings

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

def Key.bound (K : Key) := K.n + 3*K.l + K.R + 8*K.N

theorem Recurs.latest (hr : D.Recurs x) (K : Key) (t : ℕ) :
    ∃ k, D.dates K x k ≤ t ∧ t < D.dates K x (k+1) := by
  have he : ∃ k, t < D.dates K x (k+1) :=
    ⟨t,(hr.incr K).id_le (t+1)⟩
  refine ⟨first _,?_,first_spec he⟩
  cases h : first (fun k => t < D.dates K x (k+1)) with
  | zero => exact Nat.zero_le _
  | succ k =>
    exact le_of_not_gt (first_min (p := fun i => t < D.dates K x (i+1))
      (i := k) (by omega))

theorem dates_zero (D : Log G X) (K : Key) (x : X) : D.dates K x 0 = 0 := rfl

theorem Opening.initial_by (ho : D.Opening K.bound x t) : D.dates K x 1 ≤ t := by
  have ht := ho.1
  unfold Key.bound at ht
  obtain ⟨s,hl,hu,hp⟩ := K.soon (t-K.bound) (by unfold Key.bound; omega)
  have hl' := K.len
  have hst : s ≤ t := by unfold Key.bound at *; omega
  apply le_trans _ hst
  apply dates_le (k := 0) (by rw [dates_zero]; omega)
  rw [dates_zero,Ask,if_pos rfl]
  exact ⟨hp,ho.2.part (by unfold Key.bound; omega) hst (by unfold Key.bound at *; omega)⟩

theorem Reach.date (hr : D.Reach K.bound x t) (hx : D.Recurs x) :
    ∃ k, D.dates K x k = t := by
  induction hr with
  | @start t ho =>
    obtain ⟨k,hk,hu⟩ := hx.latest K t
    have hn := ho.initial_by
    have hp : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega] at hu
      exact (not_le_of_gt hu) hn
    have hday : D.dates K x k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hp ((hx.incr K).id_le k))
    have ht := (ho.2.last (by have := K.len; unfold Key.bound; omega)).center
    refine ⟨k,le_antisymm hk ?_⟩
    by_contra! h
    exact (Nat.not_le_of_gt hu) (dates_le h (by
      rw [Ask,if_neg hday]
      exact ht.hit _ _))
  | @renew h t hh ht ha ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk,hu⟩ := hx.latest K t
    have hl : h ≤ D.dates K x k := by
      rw [← hj]
      apply (hx.incr K).monotone
      by_contra! hlt
      have := (hx.incr K).monotone (show k+1 ≤ j from hlt)
      omega
    have hm := hh.min
    have hn := K.pos
    unfold Key.bound at hm
    refine ⟨k,le_antisymm hk ?_⟩
    by_contra! h
    exact (Nat.not_le_of_gt hu) (dates_le h (by
      rw [Ask,if_neg (by omega)]
      exact ha.mono (by unfold Key.bound; omega) hl))

theorem read_pass (hr : D.Recurs x) (he : D.read K x = D.read K y) : D.Pass K.bound x y := by
  intro h hh t ht
  obtain ⟨k,hk,hu⟩ := hr.latest K (t-1)
  obtain ⟨j,hj⟩ := hh.date hr
  have hm := hh.min
  have hn := K.pos
  unfold Key.bound at hm
  have hl : h ≤ D.dates K x k := by
    rw [← hj]
    apply (hr.incr K).monotone
    by_contra! hlt
    have := (hr.incr K).monotone (show k+1 ≤ j from hlt)
    omega
  have hne : D.dates K x k ≠ 0 := by omega
  have hb : 8*K.N ≤ K.bound := by unfold Key.bound; omega
  by_cases hed : t = D.dates K x (k+1)
  · rw [hed]
    exact (read_hit he k hne).weaken hb hl
  apply Agree.blank
  · intro ha
    have hle := dates_le (show D.dates K x k < t by omega)
      (by rw [Ask,if_neg hne]; exact ha.mono hb hl)
    omega
  · intro ha
    have ha' : D.dates K y k = D.dates K x k := congrFun (read_dates he).symm k
    have hle := dates_le (show D.dates K y k < t by omega)
      (by rw [ha',Ask,if_neg hne]; exact ha.mono hb hl)
    rw [← read_dates he] at hle
    omega

theorem read_p (hx : D.Recurs x) (hy : D.Recurs y) (he : D.read K x = D.read K y) :
    D.P K.bound x y := ⟨read_pass hx he,read_pass hy he.symm⟩

end Log
end SolvableHyperfinite
