import SolvableProof.ParallelView

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

variable {A : Subgroup Γ} {F : Finset Γ} {Z : Panel A k F (disk D.L r)}

scoped instance prodEq {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableEq U] [MeasurableEq V] : MeasurableEq (U × V) := by
  constructor
  change BM fun p : (U × V) × (U × V) => p.1 = p.2
  have h : BM (fun p : (U × V) × (U × V) => p.1.1 = p.2.1) :=
    BM.eq (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have h' : BM (fun p : (U × V) × (U × V) => p.1.2 = p.2.2) :=
    BM.eq (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  exact (h.conj h').of_iff (fun _ => Prod.ext_iff.symm)

namespace View

variable (E : View C p r b Z) (i : Bool) (d : Option (Fin k))

def here (α : X × J) := E.W.good i α.1 ∧ α.2 ∈ C.addr p ∧ E.selected i d α

theorem bm_here : BM (E.here i d) :=
  ((E.W.bm_good i).pull measurable_fst).conj
    ((BM.test measurable_snd (· ∈ C.addr p)).conj (E.bm_selected i d))

def cell : Cell (product D J) :=
  Cell.label _ (E.bm_here i d) (E.bm_label i d)

theorem dom : (E.cell i d).dom α ↔ E.here i d α :=
  ⟨fun h => h.1,fun h => ⟨h,h,D.refl,rfl⟩⟩

theorem same (hx : E.here i d α) (hy : E.here i d β)
    (h : D.J r (C.value α) l (C.value β))
    (hl : l ∈ d.elim F (fun _ => disk D.L r)) : E.cell i d α β := by
  obtain ⟨x,u⟩ := α
  obtain ⟨y,w⟩ := β
  have hu : u ∈ C.addr p := hx.2.1
  have hw : w ∈ C.addr p := hy.2.1
  have e := Z.localize d (E.name i (y,w)) (l • E.name i (x,u))
    (fun _ h' => (E.matched i hx.1 hu hw h h').1)
  have he := Z.ok d (E.name i (x,u)) l hx.2.2 (e.1.mp hy.2.2) hl
  rw [←e.2] at he
  have h₁ := Z.mem d _ hx.2.2
  have h₂ := Z.mem d _ hy.2.2
  refine ⟨hx,hy,(C.to_root hu hw h).front.ambient,?_⟩
  exact (E.by_test i (Z.ratios _ h₁ _ h₂ l h.disk) he).trans
    (E.matched i hx.1 hu hw h (Z.sub h₂)).2.symm

def limit := (Z.R.sup (fun g => D.L.len g+1)) + (2*E.W.cost+1) +
  (Z.R.sup (fun g => D.L.len g+1))

theorem back (h : E.cell i d α β) :
    D.J E.limit (C.value α) ((E.rep i d β)⁻¹ * E.rep i d α) (C.value β) := by
  let v := E.rep i d α
  let w := E.rep i d β
  have h₁ : v ∈ Z.R := Z.mem _ _ h.1.2.2
  have h₂ : w ∈ Z.R := Z.mem _ _ h.2.1.2.2
  let m := Z.R.sup (fun g => D.L.len g+1)
  have a : D.J m (C.value α) v (v • C.value α) :=
    (act D _ _).mono (Finset.le_sup (f := fun g => D.L.len g+1) h₁)
  have c : D.J m (C.value β) w (w • C.value β) :=
    (act D _ _).mono (Finset.le_sup (f := fun g => D.L.len g+1) h₂)
  have e : D.link (C.value α) (C.value β) :=
    D.toAmbient.join (D.toAmbient.rev (D.orbit _ _))
      (D.toAmbient.join h.2.2.1 (D.orbit _ _))
  have g : D.Move E.W.cost (v • C.value α) 1 (w • C.value β) := by
    refine ⟨D.toAmbient.join a.rev.front.ambient (D.toAmbient.join e c.front.ambient),?_⟩
    rw [one_smul]
    exact E.W.bound i h.2.2.2.symm
  have j := g.j (p := 2*E.W.cost+1) (by omega) (by rw [D.L.len_one]; omega)
  have hh := (a.join j).join c.rev
  rw [one_mul] at hh
  exact hh

theorem bound (h : E.cell i d α β) : D.U (C.h p+E.limit+C.h p) α.1 β.1 :=
  (C.to_root h.1.2.1 h.2.1.2.1 (E.back i d h)).u

theorem horizontal (h : E.cell i none α β) :
    ∃ l ∈ A, D.J E.limit (C.value α) l (C.value β) :=
  ⟨_,A.mul_mem (A.inv_mem (Z.horiz _ h.2.1.2.2)) (Z.horiz _ h.1.2.2),E.back i none h⟩

end View

end Parallel
end SolvableHyperfinite
