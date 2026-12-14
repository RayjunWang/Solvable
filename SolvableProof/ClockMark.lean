import SolvableProof.Clock

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

/-- Use a separate bit for infinite runs, then the parity of a finite run. -/
def mark (g : ℕ → Prop) : Bool × Bool :=
  (decide (∀ n, g n),decide (first (fun n => ¬ g n) % 2 = 0))

theorem mark_all {g h : ℕ → Prop} (e : mark g = mark h) : (∀ n, g n) ↔ (∀ n, h n) := by
  simpa only [mark, decide_eq_decide] using congrArg Prod.fst e

theorem mark_skip {g h : ℕ → Prop} (e : mark g = mark h) (hg : g 0)
    (hs : ∀ n, g (n+1) ↔ h n) : ∀ n, g n := by
  by_contra hn
  have hm := mt (mark_all e).mpr hn
  push Not at hn hm
  have hk : first (fun n => ¬g n) = first (fun n => ¬h n) + 1 := by
    apply le_antisymm
    · exact first_le (p := fun n => ¬g n) (mt (hs _).mp (first_spec hm))
    · have ht := first_spec hn
      cases ha : first (fun n => ¬g n) with
      | zero => rw [ha] at ht; contradiction
      | succ n =>
        rw [ha] at ht
        exact Nat.succ_le_succ (first_le (p := fun i => ¬h i) (mt (hs n).mpr ht))
  simp only [mark,Prod.mk.injEq,decide_eq_decide] at e
  have := e.2
  omega

theorem mark_meas {g : X → ℕ → Prop} (hg : ∀ n, BM fun x => g x n) :
    Measurable (fun x => mark (g x)) := by
  have hf : Measurable (fun x => first (fun n => ¬g x n)) :=
    first_meas (r := fun x n => ¬g x n) fun i => (hg i).neg
  exact (BM.all hg).bool.prodMk (BM.test hf (fun n => n % 2 = 0)).bool

variable {F : X → Field}

theorem BField.after (hf : BField F) (r h b) : Measurable (fun x => Clock.after (F x) r h b) :=
  first_meas fun _ => (BM.const _).conj (hf _ _ _)

theorem BField.after₂ (hf : BField F) (r) {h b : X → ℕ} (hh : Measurable h) (hb : Measurable b) :
    Measurable (fun x => Clock.after (F x) r (h x) (b x)) :=
  pick_meas (g := fun x a => Clock.after (F x) r a.1 a.2) (hh.prodMk hb)
    fun _ => hf.after _ _ _

theorem BField.date (hf : BField F) (r h k) : Measurable (fun x => Clock.date (F x) r h k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact hf.after₂ r ih ih

theorem BField.vertex (hf : BField F) (r h) : BM (fun x => Vertex (F x) r h) :=
  BM.ex fun _ => (BM.eq (hf.date _ _ _) (hf.date _ _ _)).neg

theorem BField.shared (hf : BField F) (r h) : Measurable (fun x => Clock.shared (F x) r h) :=
  first_meas fun _ => (BM.eq (hf.date _ _ _) (hf.date _ _ _)).neg

theorem BField.prior (hf : BField F) (r h) : Measurable (fun x => Clock.prior (F x) r h) :=
  pick_meas (g := fun x n => Clock.date (F x) r h n) (hf.shared r h) fun _ => hf.date _ _ _

theorem BField.tick (hf : BField F) (r) {h : X → ℕ} (hh : Measurable h) :
    Measurable (fun x => Clock.tick (F x) r (h x)) :=
  count_map₂ (hf.after₂ _ hh hh) (hf.after₂ _ hh hh) min

theorem BField.orient (hf : BField F) (r) {h : X → ℕ} (hh : Measurable h) :
    Measurable (fun x => Clock.orient (F x) r (h x)) :=
  (BM.test₂ (hf.after₂ _ hh hh) (hf.after₂ _ hh hh) (· < ·)).bool

end SolvableHyperfinite.Clock
