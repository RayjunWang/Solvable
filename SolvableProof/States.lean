import SolvableProof.HorizontalTrial

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

/-- Bounds for both permanent equivalences at the end of a date. -/
structure State (C : Config D π) (p : ℕ) where
  W : Bool → Part (product D J)
  b : ℕ
  size : ∀ i ⦃α β⦄, W i α β → D.U b α.1 β.1
  wide : ∀ i ⦃α β⦄, W i α β → α = β ∨ β.2 ∈ C.addr p
  slot : ∀ i ⦃α β⦄, W i α β → ∃ l ∈ C.Λ p, D.J b (C.value α) l (C.value β)

def State.zero (C : Config D π) : State C 0 where
  W _ := Part.diag _
  b := 0
  size := by rintro i α β rfl; exact U.refl _ _ _
  wide _ _ _ e := Or.inl e
  slot := by rintro i α β rfl; exact ⟨1,(C.Λ 0).one_mem,Sys.J.refl _ _ _⟩

variable (B : State C p) (T : Trial C (p+1) B.b s)

namespace State

theorem wider (h : B.W i α β) (ha : α.2 ∈ C.addr (p+1)) : β.2 ∈ C.addr (p+1) := by
  rcases B.wide i h with rfl|e
  · exact ha
  · exact C.up (Nat.le_succ _) e

/-- Safety requires the entire old class to lie in the residual domain. -/
def safe (i : Bool) (α : X × J) :=
  ∀ β, B.W i α β → β.2 ∈ C.addr (p+1) ∧ (T.R i).dom β

theorem bm_safe (i : Bool) : BM (B.safe T i) :=
  (product D J).forall_of (f := id) measurable_id (fun _ _ e => (B.W i).ambient e)
    (fun _ hf => (B.W i).br.pull measurable_id hf)
    (fun _ hf => (BM.test (measurable_snd.comp hf) (· ∈ C.addr (p+1))).conj
      ((T.R i).bm.pull hf))

def onAt (i : Bool) (α : X × J) := ∀ β, B.W i α β →
  β.2 ∈ C.addr (p+1) ∧ ∀ y, D.U (p+1) β.1 y → ∀ u ∈ C.addr (p+1), B.safe T i (y,u)

theorem bm_on (i : Bool) : BM (B.onAt T i) := by
  apply (product D J).forall_of (f := id) measurable_id
  · exact fun _ _ h => (B.W i).ambient h
  · exact fun _ hf => (B.W i).br.pull measurable_id hf
  intro f hf
  apply (BM.test (measurable_snd.comp hf) (· ∈ C.addr (p+1))).conj
  apply D.toAmbient.forall_of (measurable_fst.comp hf)
  · exact fun _ _ e => e.ambient
  · exact fun _ hg => (D.br_u _).pull (measurable_fst.comp hf) hg
  intro g hg
  exact BM.all (fun u => (BM.const _).imp ((B.bm_safe T i).pull (hg.prodMk measurable_const)))

theorem const_on (h : B.W i α β) (ha : B.onAt T i α) : B.onAt T i β :=
  fun _ e => ha _ ((B.W i).join h e)

theorem good_on (h : ∀ y, D.U (radius B.b (p+1)) x y → ¬T.aux.dom y)
    (hu : u ∈ C.addr (p+1)) : B.onAt T (T.pick x) (x,u) := by
  intro β hb
  refine ⟨B.wider hb hu,?_⟩
  intro y hy v hv γ hc
  have e := B.wider hc hv
  have hr : D.U (radius B.b (p+1)) x γ.1 :=
    ((B.size _ hb).join hy).join (B.size _ hc)
  exact ⟨e,T.near hr (h _ hr) e⟩

def block (i : Bool) : Cell (product D J) := (T.R i).cut (B.bm_safe T i)

theorem stable (i : Bool) : (B.block T i).Stable (B.W i) := by
  intro α β ha e
  have h : B.safe T i α := ha.1
  have h' : B.safe T i β := fun _ f => h _ ((B.W i).join e f)
  obtain ⟨l,hl,hh⟩ := B.slot _ e
  exact ⟨h,h',T.old i ha.2.2 (h _ e).2 ⟨l,C.grow (Nat.le_succ _) hl,hh⟩⟩

def step : State C (p+1) where
  W i := (B.block T i).absorb (B.W i) (B.stable T i)
  b := B.b+T.cost
  size := by
    rintro i α β (h|h)
    · exact (T.level i h.2.2).1.mono (Nat.le_add_left _ _)
    · exact (B.size i h.2).mono (Nat.le_add_right _ _)
  wide := by
    rintro i α β (h|h)
    · exact Or.inr (h.2.1 β ((B.W i).refl β)).1
    · exact (B.wide i h.2).imp_right (fun e => C.up (Nat.le_succ _) e)
  slot := by
    rintro i α β (h|h)
    · obtain ⟨l,hl,hh⟩ := (T.level i h.2.2).2
      exact ⟨l,hl,hh.mono (Nat.le_add_left _ _)⟩
    · obtain ⟨l,hl,hh⟩ := B.slot i h.2
      exact ⟨l,C.grow (Nat.le_succ _) hl,hh.mono (Nat.le_add_right _ _)⟩

theorem extends_old (i : Bool) : (B.W i).nest ((B.step T).W i) :=
  Cell.absorb_nest _ _ (B.stable T i)

theorem links (h : B.onAt T i (x,w)) (e : D.J (p+1) x g y)
    (hu : u ∈ C.addr (p+1)) (hv : u*π g ∈ C.addr (p+1)) :
    (B.step T).W i (x,u*π g) (y,u) := by
  have hs := (h _ ((B.W i).refl _)).2
  have ha := hs x (U.refl _ _ _) _ hv
  have hb := hs y e.u _ hu
  exact Or.inl ⟨ha,hb,T.lift i e (ha _ ((B.W i).refl _)).2 (hb _ ((B.W i).refl _)).2⟩

end State

end Parallel
end SolvableHyperfinite
