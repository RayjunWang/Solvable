import SolvableProof.Catalog

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

namespace Run

variable (R : Run C)

variable (T : ℕ → Target π) (i : Bool) (k : ℕ)

def home (F : Tower (R.data T i k)) (hF : ∀ α, F.captures α) : Home D where
  row n := pull D (F.row n)
  mono _ _ h _ _ a := F.mono h a
  cover x y h := hF (x,1) (y,1) (R.quotient_pair _ _ h)

theorem quick_home (h : (R.data T i k).Regular) :
    ∃ H : Home D, ∀ j m x, ∃ b, ∀ y, H.row m x y → R.Good T i k y → (T j).quick D b y := by
  obtain ⟨F,hF⟩ := h
  refine ⟨R.home T i k F (fun z => hF z trivial),?_⟩
  intro j m x
  obtain ⟨b,hb⟩ := R.uniform T i k x m j
  exact ⟨b,fun _ e => hb _ (F.bound e)⟩

end Run

theorem pass (hΓ : derivedSeries Γ (n+1) = ⊥)
    [MeasurableSpace (Level Γ n)] [MeasurableSingletonClass (Level Γ n)] [Countable (Level Γ n)]
    {C : Config D (proj Γ n)} (R : Run C) (Z : Catalog Γ n)
    (hr : ∀ i k, (R.data Z.list i k).Regular) : D.Regular := by
  have small (i k) : D.Small (R.Good Z.list i k) := by
    obtain ⟨H,hH⟩ := R.quick_home Z.list i k (hr i k)
    have hp : Z.Passed H (R.Good Z.list i k) := hH
    exact criterion hΓ (R.live_bm _ _) (R.live_inv _ _) hp.heights (fun _ h => hp.lists h)
  apply R.rare.cover (Small.count (p := fun i => fun x => ∃ k, R.Good Z.list i k x)
    (fun i => Small.count (small i)))
  intro x
  exact or_iff_not_imp_left.mpr fun h => R.live_cover (R.tests Z.list) (not_not.mp h)

end Parallel

open Parallel

/-- Uniform induction, with enough space for one more address coordinate. -/
def RegularAt (n : ℕ) :=
  ∀ (Γ : Type u) [Group Γ] [Countable Γ] (X : Type (max u v)) [MeasurableSpace X]
    [MeasurableEq X] [MulAction Γ X] [MeasurableConstSMul Γ X] (D : Sys Γ X),
    derivedSeries Γ (n+1) = ⊥ → D.Regular

theorem records (n : ℕ) : RegularAt.{u,v} n := by
  induction n with
  | zero =>
    intro Γ _ _ X _ _ _ _ D h
    exact Parallel.base D h
  | succ n ih =>
    intro Γ _ _ X _ _ _ _ D h
    letI : Countable (Level Γ (n+1)) := (onto Γ _).countable
    letI : MeasurableSpace (Level Γ (n+1)) := ⊤
    letI : MeasurableSingletonClass (Level Γ (n+1)) := ⟨fun _ => trivial⟩
    letI : IsMulCommutative (proj Γ (n+1)).ker := by
      rw [proj_ker]
      exact last_comm h
    obtain ⟨C⟩ := configure D (onto Γ (n+1))
    obtain ⟨R⟩ := run C
    obtain ⟨Z⟩ := catalog (Γ := Γ) (n := n+1)
    exact pass h R Z (fun i k => ih _ _ _ (lower_level Γ (n+1)))

end SolvableHyperfinite
