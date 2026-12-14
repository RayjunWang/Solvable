import SolvableProof.Tower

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

def firstGood (F : ℕ → Tower D) (x : X) := first fun k => (F k).captures x

theorem firstGood_same (F : ℕ → Tower D) (hx : D.E x y) : firstGood F x = firstGood F y :=
  congrArg first (funext fun k => propext ((F k).inv.iff hx))

theorem bm_firstGood (F : ℕ → Tower D) : Measurable (firstGood F) :=
  first_meas (r := fun x k => (F k).captures x) fun k => (F k).bm

def combine (F : ℕ → Tower D) : Tower D where
  row m :=
    { rel := fun x y => (F (firstGood F x)).row m x y
      br := BM.index (r := fun z : X × X => fun i => (F i).row m z.1 z.2)
        ((bm_firstGood F).comp measurable_fst) fun i => ((F i).row m).br
      ambient := fun _ _ h => ((F _).row m).ambient h
      equiv := by
        refine ⟨fun _ => ((F _).row _).refl _,?_,?_⟩
        · intro x y h
          have e := firstGood_same F ((F _).bound h).e
          rw [← e]
          exact ((F _).row _).rev h
        · intro x y z h k
          have e := firstGood_same F ((F _).bound h).e
          rw [← e] at k
          exact ((F _).row _).join h k }
  mono _ _ h x _ k := (F (firstGood F x)).mono h k
  bound _ x _ h := (F (firstGood F x)).bound h

theorem Small.count {I : Type*} [Countable I] {p : I → X → Prop}
    (h : ∀ i, D.Small (p i)) : D.Small (fun x => ∃ i, p i x) := by
  cases isEmpty_or_nonempty I with
  | inl hI => exact (Small.empty D).sub fun _ ⟨i,_⟩ => isEmptyElim i
  | inr hI =>
    obtain ⟨e,he⟩ := exists_surjective_nat I
    choose F hF using fun n => h (e n)
    refine ⟨combine F,?_⟩
    rintro x ⟨i,hi⟩
    obtain ⟨k,rfl⟩ := he i
    have hx : (F (firstGood F x)).captures x :=
      first_spec (p := fun n => (F n).captures x) ⟨k,hF k x hi⟩
    exact fun y hy => hx _ hy

theorem Small.or (hp : D.Small P) (hq : D.Small Q) :
    D.Small (fun x => P x ∨ Q x) := by
  let V := fun i : Bool => if i then P else Q
  have hv (i : Bool) : D.Small (V i) := by cases i; exact hq; exact hp
  apply (Small.count hv).sub
  rintro x (h|h)
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

theorem Small.none (h : ∀ x, ¬P x) : D.Small P :=
  (Small.empty D).sub fun _ hp => h _ hp

theorem Small.cover (hp : D.Small P) (hq : D.Small Q) (h : ∀ x, P x ∨ Q x) :
    D.Regular := (hp.or hq).sub fun x _ => h x

theorem small_increasing (R : ℕ → Part D.toAmbient)
    (hm : ∀ ⦃i j⦄, i ≤ j → (R i).nest (R j)) (hb : ∀ n, D.Limited (R n).rel)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ k, R k x y) :
    D.Small P :=
  small_approx R hb (fun x hx y hy => by
    obtain ⟨k,hk⟩ := hc x hx y hy
    exact ⟨k,fun _ hn => hm hn hk⟩)

theorem small_uniform (R : ℕ → Part D.toAmbient)
    (hm : ∀ ⦃i j⦄, i ≤ j → (R i).nest (R j))
    (hb : ∀ n, ∃ p, ∀ ⦃x y⦄, R n x y → D.U p x y)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ k, R k x y) :
    D.Small P :=
  small_increasing R hm (fun n x => by
    obtain ⟨p,hp⟩ := hb n
    exact ⟨p,fun _ e => hp e⟩) hc

end Sys
end SolvableHyperfinite
