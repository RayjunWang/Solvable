import SolvableProof.LocalNet
import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace SolvableHyperfinite
open Filter
open scoped Classical Pointwise

variable {G X Y Z : Type*} [Group G] [MulAction G X]

def Agree (f : X → Y) (W : Finset G) (x y : X) : Prop :=
  ∀ g ∈ W, f (g • x) = f (g • y)

def pattern (f : X → Y) (W : Finset G) (x : X) : W → Y := fun g => f (g.val • x)

variable {f : X → Y} {W V : Finset G} {x y z : X}

theorem pattern_eq : pattern f W x = pattern f W y ↔ Agree f W x y :=
  ⟨fun h a ha => congrFun h ⟨a,ha⟩,fun h => funext fun a => h _ a.property⟩

theorem reads_pattern (f : X → Y) (W : Finset G) : Reads G f (pattern f W) :=
  ⟨W,fun _ _ => pattern_eq.mpr⟩

theorem Agree.refl (f : X → Y) (W : Finset G) (x : X) : Agree f W x x := fun _ _ => rfl

theorem Agree.symm (h : Agree f W x y) : Agree f W y x := fun a ha => (h a ha).symm

theorem Agree.trans (h : Agree f W x y) (h' : Agree f W y z) : Agree f W x z :=
  fun a ha => (h a ha).trans (h' a ha)

theorem Agree.mono (h : Agree f V x y) (hv : W ⊆ V) : Agree f W x y := fun a ha => h a (hv ha)

theorem Agree.eq (h : Agree f V x y) (h1 : 1 ∈ V) : f x = f y := by simpa using h 1 h1

theorem Reads.controls {q : X → Z} (h : Reads G f q) :
    ∀ᶠ V : Finset G in atTop, ∀ x y, Agree f V x y → q x = q y := by
  obtain ⟨W,hW⟩ := h
  filter_upwards [eventually_ge_atTop W] with V hV x y he
  exact hW x y (he.mono hV)

theorem agree_move (f : X → Y) (W : Finset G) (g : G) :
    ∀ᶠ V : Finset G in atTop, ∀ x y, Agree f V x y → Agree f W (g • x) (g • y) := by
  filter_upwards [eventually_ge_atTop (W.image (· * g))] with V hV x y h a ha
  simpa only [mul_smul] using h _ (hV (Finset.mem_image_of_mem _ ha))

theorem agree_moves (f : X → Y) (W T : Finset G) :
    ∀ᶠ V : Finset G in atTop, ∀ g ∈ T, ∀ x y, Agree f V x y → Agree f W (g • x) (g • y) :=
  (eventually_all_finset _).mpr (fun g _ => agree_move f W g)

theorem reads_agree (f : X → Y) (W : Finset G) (a b : G) :
    Reads G f (fun x => Agree f W (a • x) (b • x)) := by
  have h := (reads_pattern f W)
  simpa only [pattern_eq] using
    ((h.move a).pair (h.move b)).comp (fun z => z.1 = z.2)

variable {H : Type*} [Group H] (j : H →* G)

def periods (f : X → Y) (T : Finset H) (U : Finset G) (x : X) : Finset H :=
  T.filter (fun d => Agree f U (j d • x) x)

theorem mem_periods {T : Finset H} {d : H} :
    d ∈ periods j f T W x ↔ d ∈ T ∧ Agree f W (j d • x) x :=
  Finset.mem_filter

theorem reads_periods (f : X → Y) (T : Finset H) (W : Finset G) :
    Reads G f (periods j f T W) := by
  have h := reads_pi (u := fun x (d : T) => Agree f W (j d.val • x) x) (fun d => by
    simpa only [one_smul] using reads_agree f W (j d.val) 1)
  refine reads_lift h ?_
  intro x y e
  ext d
  simp only [mem_periods]
  exact and_congr_right (fun hd => iff_of_eq (congrFun e ⟨d,hd⟩))

/-- A fixed element of the generated subgroup can be tested by finite observations. -/
theorem controls_generated (f : X → Y) (W : Finset G) (T : Finset H)
    {d : H} (hd : d ∈ Subgroup.closure (T : Set H)) :
    ∀ᶠ V : Finset G in atTop, ∀ x, (∀ t ∈ T, Agree f V (j t • x) x) →
      Agree f W (j d • x) x := by
  induction hd using Subgroup.closure_induction generalizing W with
  | mem d hd =>
    filter_upwards [eventually_ge_atTop W] with V hV x h
    exact (h d hd).mono hV
  | one => exact Eventually.of_forall (fun V x _ => by rw [map_one,one_smul]; exact .refl _ _ _)
  | mul a b ha hb ia ib =>
    obtain ⟨U,hU⟩ := (agree_move f W (j a)).exists
    filter_upwards [ia W,ib U] with V hV hV' x ht
    rw [map_mul,mul_smul]
    exact (hU _ _ (hV' x ht)).trans (hV x ht)
  | inv a ha ia =>
    obtain ⟨U,hU⟩ := (agree_move f W (j a)⁻¹).exists
    filter_upwards [ia U] with V hV x ht
    rw [map_inv]
    simpa only [inv_smul_smul] using (hU _ _ (hV x ht)).symm

theorem controls_sublist (f : X → Y) (W : Finset G) (T L : Finset H) :
    ∀ᶠ V : Finset G in atTop, ∀ d ∈ L, ∀ x,
      d ∈ Subgroup.closure (periods j f T V x : Set H) → Agree f W (j d • x) x := by
  have h : ∀ᶠ V : Finset G in atTop, ∀ d ∈ L, ∀ S ∈ T.powerset,
      d ∈ Subgroup.closure (S : Set H) → ∀ x,
      (∀ t ∈ S, Agree f V (j t • x) x) → Agree f W (j d • x) x := by
    apply (eventually_all_finset L).mpr
    intro d _
    apply (eventually_all_finset _).mpr
    intro S _
    by_cases hd : d ∈ Subgroup.closure (S : Set H)
    · exact (controls_generated j f W S hd).mono (fun V h _ => h)
    · exact Eventually.of_forall fun _ he => (hd he).elim
  filter_upwards [h] with V hv d hd x hx
  exact hv d hd (periods j f T V x) (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    hx x (fun t ht => ((mem_periods _).mp ht).2)

theorem reads_of_tests {I : Type*} [Finite I] {p : X → I → Prop}
    {r : X → Z} (h : ∀ i, Reads G f (fun x => p x i))
    (hr : ∀ x y, (∀ i, p x i ↔ p y i) → r x = r y) : Reads G f r :=
  reads_lift (reads_pi h) (fun x y e => hr x y (fun i => iff_of_eq (congrFun e i)))


end SolvableHyperfinite
