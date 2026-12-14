import SolvableProof.Records

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log


variable [Countable G] (D : Log G X)

theorem bm_onAt (t : ℕ) : BM (fun x => D.onAt x t) := BM.code (D.borel t 0) true

theorem bm_full (t r : ℕ) : BM (fun x => D.Full x t r) :=
  BM.all fun g => (BM.const _).imp ((D.bm_onAt t).pull (measurable_const_smul g))

theorem bm_block (t l R : ℕ) : BM (fun x => D.Block x t l R) :=
  BM.all fun s => (BM.const _).imp ((BM.const _).imp (D.bm_full s R))

theorem bm_recurs : BM D.Recurs :=
  BM.all fun _ => BM.all fun _ => BM.all fun _ => BM.ex fun _ =>
    (BM.const _).conj (BM.all fun _ => (BM.const _).imp ((BM.const _).imp (D.bm_full _ _)))

theorem bm_opening (N t : ℕ) : BM (fun x => D.Opening N x t) :=
  (BM.const _).conj (D.bm_block t N N)

theorem bm_hit (N h t : ℕ) : BM (fun x => D.Hit N x h t) :=
  BM.ex fun g => (BM.const _).conj ((D.bm_onAt t).pull (measurable_const_smul g))

theorem bm_reach (N t : ℕ) : BM (fun x => D.Reach N x t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hb : BM (fun x => D.Opening N x t ∨
        ∃ a : Fin t, D.Reach N x a ∧ D.Hit N x a t) :=
      (D.bm_opening _ _).disj (BM.ex fun a => (ih a a.isLt).conj (D.bm_hit _ _ _))
    apply hb.of_iff
    intro x
    constructor
    · rintro (ho|⟨a,ha,hb⟩)
      · exact .start ho
      · exact .renew ha a.isLt hb
    · intro h
      cases h with
      | start ho => exact Or.inl ho
      | renew ha hlt hh => exact Or.inr ⟨⟨_,hlt⟩,ha,hh⟩

variable {Z : Type*} [MeasurableSpace Z] {f g : Z → X}

theorem bm_agree (hf : Measurable f) (hg : Measurable g) (N h t) :
    BM (fun z => D.Agree N (f z) (g z) h t) :=
  BM.all fun v => (BM.const _).imp (BM.all fun j => (BM.const _).imp
    (BM.eq ((D.borel t j).comp ((measurable_const_smul v).comp hf))
      ((D.borel t j).comp ((measurable_const_smul v).comp hg))))

theorem bm_pass (hf : Measurable f) (hg : Measurable g) (N) :
    BM (fun z => D.Pass N (f z) (g z)) :=
  BM.all fun h => ((D.bm_reach N h).pull hf).imp
    (BM.all fun t => (BM.const _).imp (D.bm_agree hf hg _ _ _))

theorem bm_p (hf : Measurable f) (hg : Measurable g) (N) :
    BM (fun z => D.P N (f z) (g z)) :=
  (D.bm_pass hf hg N).conj (D.bm_pass hg hf N)

theorem bm_tail (hf : Measurable f) (hg : Measurable g) :
    BM (fun z => D.Tail (f z) (g z)) :=
  BM.ex fun n => (BM.const _).conj (D.bm_p hf hg n)

end Log
end SolvableHyperfinite
