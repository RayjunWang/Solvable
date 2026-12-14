import SolvableProof.Panel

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

variable {A : Subgroup Γ} {F : Finset Γ}

def rangeTest (C : Config D π) (p r : ℕ) (Z : Panel A k F (disk D.L r)) :=
  disk D.L (C.h p+r+C.h p) ∪ (Z.U * (C.addr p).image C.σ) ∪ Z.T

structure View (C : Config D π) (p r b : ℕ) (Z : Panel A k F (disk D.L r)) where
  W : Transfer D b (12^(C.h p+r+C.h p)) (rangeTest C p r Z)

theorem view (C : Config D π) (p r b : ℕ) (Z : Panel A k F (disk D.L r)) :
    Nonempty (View C p r b Z) := by
  obtain ⟨W⟩ := transfer D b (12^(C.h p+r+C.h p)) (rangeTest C p r Z)
  exact ⟨⟨W⟩⟩

variable {Z : Panel A k F (disk D.L r)}

namespace View

variable (E : View C p r b Z) (i : Bool)

def name (α : X × J) : Name Γ Z.q :=
  ⟨fun g => Z.code fun s => E.W.color i s.val (g • C.value α)⟩

def selected (d : Option (Fin k)) (α : X × J) := (Z.piece d).useAt (E.name i α)

def rep (d : Option (Fin k)) (α : X × J) := (Z.piece d).rep (E.name i α)

def label (d : Option (Fin k)) (α : X × J) := E.W.read i (E.rep i d α • C.value α)

def sample (α : X × J) : Z.U → Fin Z.q := fun v => E.name i α v.val

def restore (Z : Panel A k F (disk D.L r)) (f : Z.U → Fin Z.q) : Name Γ Z.q :=
  ⟨fun g => if h : g ∈ Z.U then f ⟨g,h⟩ else Z.code default⟩

theorem bm_sample : Measurable (E.sample i) :=
  measurable_pi_lambda _ (fun v =>
    count_map (measurable_pi_lambda _ (fun s : Z.T => (E.W.bm_color i s.val).comp
      ((measurable_const_smul v.val).comp C.bm_value))) Z.code)

variable (d : Option (Fin k))

theorem restores (α : X × J) :
    (Z.piece d).useAt (restore Z (E.sample i α)) = E.selected i d α ∧
    (Z.piece d).rep (restore Z (E.sample i α)) = E.rep i d α :=
  Z.localize d _ _ (fun g hg => by simp [restore,hg,sample])

theorem bm_selected : BM (E.selected i d) :=
  (BM.test (E.bm_sample i) (fun f => (Z.piece d).useAt (restore Z f))).of_iff
    (fun x => iff_of_eq (E.restores i d x).1)

theorem bm_label : Measurable (E.label i d) := by
  have h := pick_meas (g := fun x f => E.W.read i ((Z.piece d).rep (restore Z f) • C.value x))
    (E.bm_sample i) (fun f => (E.W.bm_read i).comp
      ((measurable_const_smul _).comp C.bm_value))
  have e : (fun x => E.W.read i ((Z.piece d).rep (restore Z (E.sample i x)) • C.value x)) =
      E.label i d := funext fun x => by rw [(E.restores i d x).2]; rfl
  exact e ▸ h

theorem matched (hx : E.W.good i x) (hu : u ∈ C.addr p) (hw : w ∈ C.addr p)
    (h : D.J r (C.value (x,u)) l (C.value (y,w))) (ha : a ∈ Z.U) :
    E.name i (y,w) a = E.name i (x,u) (a*l) ∧
    E.W.read i (a • C.value (y,w)) = E.W.read i ((a*l) • C.value (x,u)) := by
  have hr := C.to_root hu hw h
  have hg : (C.σ w)⁻¹*l*C.σ u ∈ rangeTest C p r Z :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hr.disk)
  have hv : a*C.σ w ∈ rangeTest C p r Z := Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mul_mem_mul ha (Finset.mem_image_of_mem _ hw)))
  have hh (s : Γ) (hs : s ∈ Z.T) :=
    E.W.same i hx hr.front hg hv (Finset.mem_union_right _ hs)
  refine ⟨?_,?_⟩
  · apply congrArg Z.code
    funext s
    simpa [Config.value,mul_smul] using (hh _ s.property).2
  · simpa [Config.value,mul_smul] using (hh _ Z.one).1

theorem by_test (hs : f*a⁻¹ ∈ Z.T) (e : E.name i α a = E.name i α f) :
    E.W.read i (a • C.value α) = E.W.read i (f • C.value α) := by
  have h : E.W.color i (f*a⁻¹) (a • C.value α) = E.W.color i (f*a⁻¹) (f • C.value α) :=
    congrFun (Z.code.injective e) ⟨_,hs⟩
  have he : (f*a⁻¹) • a • C.value α = f • C.value α := by simp [mul_smul]
  exact (E.W.works i _ _ (by rwa [he])).trans (congrArg (E.W.read i) he)

end View

end Parallel
end SolvableHyperfinite
