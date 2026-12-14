import SolvableProof.ChartTheorem

set_option autoImplicit false
set_option maxHeartbeats 1450000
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

def product (D : Sys Γ X) (J : Type u) [Group J] [Countable J] [MeasurableSpace J] :
    Ambient (X × J) := by
  let A := D.toAmbient
  refine Ambient.ofMap (fun z w => A.link z.1 w.1) ⟨fun _ => A.refl,
    fun h => A.rev h,fun h k => A.join h k⟩
    (fun i : ℕ × J => fun z => (A.move i.1 z.1,i.2))
    (fun i => ((A.bm_move i.1).comp measurable_fst).prodMk measurable_const) ?_
  rintro ⟨x,v⟩ ⟨y,w⟩
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (A.enum x y).mp h
    exact ⟨(n,w),Prod.ext hn rfl⟩
  · rintro ⟨⟨n,a⟩,h⟩
    exact (A.enum _ _).mpr ⟨n,congrArg Prod.fst h⟩

/-- Choice of addresses and lifts. -/
structure Config (D : Sys Γ X) (π : Γ →* J) where
  σ : J → Γ
  lift : ∀ v, π (σ v) = v
  one : σ 1 = 1
  L : ProperIntegerLength J

theorem configure (D : Sys Γ X) (hπ : Function.Surjective π) : Nonempty (Config D π) := by
  let σ (u : J) := if u = 1 then 1 else (hπ u).choose
  refine ⟨σ,?_,by simp [σ],ProperIntegerLength.ofCountable J⟩
  intro u
  by_cases h : u = 1
  · simp [σ,h]
  · simp [σ,h,(hπ u).choose_spec]

def width (p : ℕ) := 10*(p+1)^3

theorem width_mono : Monotone width := by
  intro a b h
  unfold width
  gcongr

theorem act (D : Sys Γ X) (g : Γ) (x : X) : D.J (D.L.len g+1) x g (g • x) :=
  (D.action g x 0).j (by omega) (by omega)

variable (C : Config D π)

namespace Config

def addr (p : ℕ) := disk C.L (width p)

def h (p : ℕ) := (C.addr p).sup (fun v => D.L.len (C.σ v)+1)

def Λ (p : ℕ) := band π.ker D.L (C.h p+p+C.h p)

def value (z : X × J) := C.σ z.2 • z.1

theorem bm_value : Measurable C.value :=
  pick_meas (g := fun x v => C.σ v • x.1) measurable_snd
    (fun v => (measurable_const_smul _).comp measurable_fst)

theorem at_one (x : X) : C.value (x,1) = x := by simp [value,C.one]

theorem mem (u : J) (p : ℕ) : u ∈ C.addr p ↔ C.L.len u ≤ width p := mem_disk _ _ _

theorem root (p : ℕ) : 1 ∈ C.addr p :=
  (C.mem _ _).mpr (by rw [C.L.len_one]; exact Nat.zero_le _)

theorem up (hp : p ≤ q) : C.addr p ⊆ C.addr q :=
  fun _ h => (C.mem _ _).mpr (((C.mem _ _).mp h).trans (width_mono hp))

theorem hmono (hp : p ≤ q) : C.h p ≤ C.h q :=
  Finset.sup_mono (C.up hp)

theorem grow (hp : p ≤ q) : C.Λ p ≤ C.Λ q :=
  band_mono (Nat.add_le_add (Nat.add_le_add (C.hmono hp) hp) (C.hmono hp))

theorem cross (x : X) (hu : u ∈ C.addr p) :
    D.J (C.h p) x (C.σ u) (C.value (x,u)) :=
  (act D _ _).mono (Finset.le_sup (f := fun v => D.L.len (C.σ v)+1) hu)

theorem to_slot (hu : u ∈ C.addr p) (hw : w ∈ C.addr p) (e : D.J s x g y) :
    D.J (C.h p+s+C.h p) (C.value (x,u)) (C.σ w*g*(C.σ u)⁻¹) (C.value (y,w)) := by
  simpa only [mul_assoc] using ((C.cross x hu).rev.join e).join (C.cross y hw)

theorem to_root (hu : u ∈ C.addr p) (hw : w ∈ C.addr p)
    (e : D.J s (C.value (x,u)) l (C.value (y,w))) :
    D.J (C.h p+s+C.h p) x ((C.σ w)⁻¹*l*C.σ u) y := by
  simpa only [mul_assoc] using ((C.cross x hu).join e).join (C.cross y hw).rev

theorem across (hu : u*π g ∈ C.addr p) (hw : u ∈ C.addr p) (e : D.J p x g y) :
    ∃ l ∈ C.Λ p, D.J (C.h p+p+C.h p) (C.value (x,u*π g)) l (C.value (y,u)) := by
  have h := C.to_slot hu hw e
  refine ⟨_,band_mem ?_ h.len,h⟩
  simp [MonoidHom.mem_ker,C.lift]

end Config

end Parallel
end SolvableHyperfinite
