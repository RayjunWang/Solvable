import SolvableProof.Forced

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

/-- All the tests used in one step down the derived series. -/
structure Catalog (Γ : Type u) [Group Γ] (n : ℕ) where
  list : ℕ → Target (proj Γ n)
  point : ∀ a ∈ (proj Γ n).ker, ∃ j, (list j).set = {a}
  fiber : ∀ m, m ≤ n → ∀ u : Level Γ m,
    ∃ j, (list j).set = {g | proj Γ m g = u}

theorem catalog [IsMulCommutative (proj Γ n).ker] : Nonempty (Catalog Γ n) := by
  let A := (proj Γ n).ker
  let I := A ⊕ (Fin (n+1) × Γ)
  have hker (m : Fin (n+1)) : (proj Γ n).ker ≤ (proj Γ m.val).ker := by
    rw [proj_ker,proj_ker]
    exact derivedSeries_antitone Γ (Nat.le_of_lt_succ m.isLt)
  let f : I → Target (proj Γ n)
    | .inl a => Target.point a
    | .inr (m,g) => Target.fiber _ (hker m) (proj Γ m.val g)
  obtain ⟨e,he⟩ := exists_surjective_nat I
  refine ⟨f ∘ e,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj⟩ := he (.inl ⟨a,ha⟩)
    exact ⟨j,by rw [Function.comp_apply,hj]; rfl⟩
  · intro m hm u
    obtain ⟨g,rfl⟩ := onto Γ m u
    obtain ⟨j,hj⟩ := he (.inr (⟨m,Nat.lt_succ_of_le hm⟩,g))
    exact ⟨j,by rw [Function.comp_apply,hj]; rfl⟩

namespace Catalog

variable (Z : Catalog Γ n)

def Passed (H : Home D) (V : X → Prop) :=
  ∀ (j m : ℕ) (x : X), ∃ p, ∀ y, H.row m x y → V y → (Z.list j).quick D p y

variable {Z}

theorem Passed.lift (h : Z.Passed H V) (hm : m ≤ n) (u : Level Γ m) (b : ℕ) (x : X) :
    ∃ p, ∀ y, H.row b x y → V y → u ∈ (D.K y).map (proj Γ m) →
      ∃ l, proj Γ m l = u ∧ D.J p y l y := by
  obtain ⟨j,hj⟩ := Z.fiber m hm u
  obtain ⟨p,hp⟩ := h j b x
  refine ⟨p,?_⟩
  rintro y he hy ⟨g,hg,rfl⟩
  obtain ⟨l,hl,hl'⟩ := hp y he hy ⟨g,by rw [hj]; rfl,hg⟩
  rw [hj] at hl
  exact ⟨_,hl,hl'⟩

theorem Passed.lists (h : Z.Passed H V) (hm : m ≤ n) :
    H.Lists V (proj Γ m) := by
  intro u p x
  obtain ⟨b,hb⟩ := h.lift hm u p x
  refine ⟨disk D.L b,?_⟩
  intro y e hy hu
  obtain ⟨l,hl,hj⟩ := hb y e hy hu
  exact ⟨l,hj.disk,hj.goes,hl⟩

theorem Passed.low (h : Z.Passed H V) (ha : a ∈ (proj Γ n).ker) (m : ℕ) (x : X) :
    ∃ b, ∀ y, H.row m x y → V y → a ∈ D.K y → D.J b y a y := by
  obtain ⟨j,hj⟩ := Z.point a ha
  obtain ⟨b,hb⟩ := h j m x
  refine ⟨b,?_⟩
  intro y he hy hk
  obtain ⟨l,hl,hl'⟩ := hb y he hy ⟨a,by rw [hj]; exact Set.mem_singleton _,hk⟩
  rw [hj] at hl
  obtain rfl := Set.mem_singleton_iff.mp hl
  exact hl'

theorem Passed.heights (h : Z.Passed H V) : H.Heights V := by
  intro g m x
  let ρ := proj Γ n
  obtain ⟨p,hp⟩ := h.lift (m := n) le_rfl (ρ g) m x
  let F := (disk D.L p).filter (fun a => ρ a = ρ g)
  have hk (l : F) : g*l.val⁻¹ ∈ ρ.ker := by
    have he : ρ l.val = ρ g := (Finset.mem_filter.mp l.property).2
    simp [MonoidHom.mem_ker,he]
  have hw := Home.finite_bound
    (p := fun l : F => fun q => ∀ y, H.row m x y → V y →
      g*l.val⁻¹ ∈ D.K y → D.J q y (g*l.val⁻¹) y)
    (fun l => h.low (hk l) m x)
    (fun _ _ _ hh le y e hy hu => (hh y e hy hu).mono le)
  obtain ⟨b,hb⟩ := hw
  refine ⟨12^(p+b),?_⟩
  intro y e hy hg
  obtain ⟨l,hl,hl'⟩ := hp y e hy ⟨g,hg,rfl⟩
  have ha := hb ⟨l,Finset.mem_filter.mpr ⟨hl'.disk,hl⟩⟩ y e hy
    ((D.K y).mul_mem hg ((D.K y).inv_mem hl'.goes))
  change D.J b y (g*l⁻¹) y at ha
  simpa only [inv_mul_cancel_right] using (hl'.join ha).front

end Catalog

end Parallel
end SolvableHyperfinite
