import SolvableProof.SlotCell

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

def Compatible (Y : Cell (product D J)) (s : ℕ) :=
  ∀ ⦃α β⦄, Y.dom α → Y.dom β → D.U s α.1 β.1 → Y α β

variable {Y : Cell (product D J)}

def project (h : Compatible Y s) : Cell D.toAmbient where
  rel x y := ∃ v w, Y (x,v) (y,w)
  br := BM.ex (fun v => BM.ex (fun w => Y.br.pull
    (measurable_fst.prodMk measurable_const) (measurable_snd.prodMk measurable_const)))
  ambient _ _ e := by obtain ⟨v,w,a⟩ := e; exact Y.ambient a
  rev _ _ e := by obtain ⟨v,w,a⟩ := e; exact ⟨w,v,Y.rev a⟩
  join _ _ _ e f := by
    obtain ⟨v,w,a⟩ := e
    obtain ⟨u,r,c⟩ := f
    exact ⟨v,r,Y.join a (Y.join (h (Y.dst a) (Y.src c) (U.refl _ _ _)) c)⟩

theorem project_dom (h : Compatible Y s) : (project h).dom x ↔ ∃ u, Y.dom (x,u) :=
  ⟨fun ⟨v,w,a⟩ => ⟨v,Y.src a⟩,fun ⟨v,a⟩ => ⟨v,v,a⟩⟩

theorem project_apart (h : Compatible Y s) : (project h).Apart (D.U s) := by
  intro x y hx hy e
  obtain ⟨v,a⟩ := (project_dom h).mp hx
  obtain ⟨w,c⟩ := (project_dom h).mp hy
  exact ⟨v,w,h a c e⟩

def number (k : ℕ) : (Bool × Fin k) ≃ Fin (2*k) :=
  Fintype.equivFinOfCardEq (by simp)

variable {A : Subgroup Γ} {F : Finset Γ} {Z : Panel A k F (disk D.L r)}

namespace View

variable (E : View C p r b Z) (hs : C.h p+s+C.h p ≤ r)

include hs in
theorem compatible (i : Bool) (d : Fin k) : Compatible (E.cell i (some d)) s := by
  rintro ⟨x,u⟩ ⟨y,w⟩ hx hy ⟨g,hg⟩
  have h := (C.to_slot hx.1.2.1 hy.1.2.1 hg).mono hs
  exact E.same i (some d) hx.1 hy.1 h h.disk

def aux (hs : C.h p+s+C.h p ≤ r) : Batch D.toAmbient (2*k) :=
  ⟨fun j => project (E.compatible hs ((number k).symm j).1 ((number k).symm j).2)⟩

theorem apart : (E.aux hs).Apart (D.U s) := fun j => project_apart (E.compatible hs ((number k).symm j).1 ((number k).symm j).2)

theorem aux_bound (h : (E.aux hs).test x y) : D.U (C.h p+E.limit+C.h p) x y := by
  rcases h with rfl|⟨d,u,w,e⟩
  · exact U.refl _ _ _
  exact E.bound _ _ e

theorem residual (h : ¬ (E.aux hs).dom x) (he : E.W.good i x) (hu : u ∈ C.addr p) :
    E.here i none (x,u) := by
  refine ⟨he,hu,Z.clear _ ?_⟩
  intro d hd
  apply h
  refine ⟨number k (i,d),?_⟩
  simp only [aux,Equiv.symm_apply_apply]
  exact (project_dom _).mpr ⟨u,(E.dom _ _).mpr ⟨he,hu,hd⟩⟩

end View

end Parallel
end SolvableHyperfinite
