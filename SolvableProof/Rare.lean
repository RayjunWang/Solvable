import SolvableProof.Height

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Home

theorem finite_frequent {I : Type*} [Finite I] {P : I → ℕ → Prop}
    (h : ∀ m, ∃ n ≥ m, ∃ i, P i n) : ∃ i, ∀ m, ∃ n ≥ m, P i n := by
  by_contra! hneg
  choose a ha using hneg
  letI := Fintype.ofFinite I
  obtain ⟨n,hn,i,hi⟩ := h (Finset.univ.sup a)
  exact ha i n ((Finset.le_sup (f := a) (Finset.mem_univ i)).trans hn) hi

def trial {k : ℕ} (h : X → ℕ) (F : ℕ → Batch D.toAmbient k) (p : ℕ) (x : X) :=
  h x ≤ p ∧ (F p).dom x

theorem bm_trial {k : ℕ} {h : X → ℕ} (hh : Measurable h)
    (F : ℕ → Batch D.toAmbient k) (p : ℕ) : BM (trial h F p) :=
  (BM.test hh (· ≤ p)).conj (F p).bm

theorem small_high {k : ℕ} {h : X → ℕ} {F : ℕ → Batch D.toAmbient k}
    {V : ℕ → Test D.toAmbient} (hv : ∀ n, H.Controls (V n))
    (hf : ∀ n, H.Controls (F n).test) (hs : Visits.Far V F)
    (he : ∀ p, ∀ ⦃x y⦄, h x ≤ p → H.travel R (2*p) x y → V p x y) :
    D.Small (H.high R (trial h F)) := by
  apply (Visits.small V F hs hv hf).sub
  intro x hx
  have ha : ∀ m, ∃ p ≥ m, ∃ i, ∃ u, h u ≤ p ∧ ((F p).atI i).dom u ∧ H.travel R p x u := by
    intro m
    obtain ⟨p,hp,u,⟨hu,i,hi⟩,he⟩ := hx.visits m
    exact ⟨p,hp,i,u,hu,hi,he⟩
  obtain ⟨i,hi⟩ := finite_frequent (P := fun i p =>
    ∃ u, h u ≤ p ∧ ((F p).atI i).dom u ∧ H.travel R p x u) ha
  refine ⟨i,?_⟩
  intro y e
  obtain ⟨n,hn⟩ := H.reach R e
  obtain ⟨p,hp,u,hu,hi,ht⟩ := hi n
  have hm := (H.travel R p).rev ht
  exact ⟨p,u,hi,he p hu (H.farther _ (by omega) hm),
    he p hu (H.farther _ (by omega) (H.triangle hm hn))⟩

end Home

end Sys
end SolvableHyperfinite
