import SolvableProof.GridRoute

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite PaletteWord Filter LocalHirschHyperfinite Alphabet
open scoped Classical Pointwise IsMulCommutative

variable {G X Y Z : Type*} [Group G] [Countable G] [MulAction G X]
  {D : Subgroup G} [IsMulCommutative D]

namespace Alphabet

variable (B : Alphabet D)

def small (f : X → Y) (t : ℕ) (V : Finset G) (x : X) := periods D.subtype f (B.F t) V x
def K (f : X → Y) (t : ℕ) (V : Finset G) (x : X) := Subgroup.closure (B.small f t V x : Set D)

theorem small_mem {f : X → Y} {t : ℕ} {V : Finset G} {x : X} {g : D} :
    g ∈ B.small f t V x ↔ B.W t g ∧ Agree f V (g.val • x) x := by
  simp only [small,mem_periods,mem]
  rfl

theorem k_reads (f : X → Y) (t : ℕ) (V : Finset G) : Reads G f (B.K f t V) :=
  (reads_periods D.subtype f (B.F t) V).comp (fun S => Subgroup.closure (S : Set D))

theorem k_mono {f : X → Y} {t t' : ℕ} {V W : Finset G} {x : X}
    (ht : t ≤ t') (h : W ⊆ V) : B.K f t V x ≤ B.K f t' W x := by
  apply Subgroup.closure_mono
  intro g hg
  obtain ⟨hw,ha⟩ := B.small_mem.mp hg
  exact B.small_mem.mpr ⟨B.mono ht hw,ha.mono h⟩

def possibilities (t : ℕ) : Finset (Subgroup D) :=
  (B.F t).powerset.image (fun U : Finset D => Subgroup.closure (U : Set D))

theorem k_mem (f : X → Y) (t : ℕ) (V : Finset G) (x : X) :
    B.K f t V x ∈ B.possibilities t :=
  Finset.mem_image.mpr ⟨_,Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

/-- Agreement on every bounded label modulo the high periods, for any given
finite decision procedure. -/
def Flat (P : Subgroup D) (r : ℕ) (x : X) (q : X → Z) : Prop :=
  ∀ a b, B.W r a → B.W r b → proj P a = proj P b → q (a • x) = q (b • x)

theorem flat {f : X → Y} {q : X → Z} (hq : Reads G f q) (t r : ℕ) :
    ∀ᶠ V : Finset G in atTop, ∀ x, B.Flat (B.K f t V x) r x q := by
  obtain ⟨L,hL⟩ := hq.controls.exists
  obtain ⟨W,hW⟩ := (agree_moves f L ((B.F r).image D.subtype)).exists
  filter_upwards [controls_sublist D.subtype f W (B.F t) (B.F (r+r))]
    with V hV x a b ha hb he
  have hg : a*b⁻¹ ∈ B.K f t V x := (QuotientGroup.eq_one_iff _).mp (by
    change proj (B.K f t V x) (a*b⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel])
  have ht := hV (a*b⁻¹) (B.mem.mpr (word_mul ha (B.inverse hb))) x hg
  have he' := hW _ (Finset.mem_image_of_mem D.subtype (B.mem.mpr hb)) _ _ ht
  rw [← mul_smul,← map_mul,mul_left_comm,mul_inv_cancel, mul_one] at he'
  exact hL _ _ he'

/-- The trace of a local predicate in a finite window of the quotient. -/
def window (P : Subgroup D) (r : ℕ) (x : X) (A : X → Prop) : Set (D ⧸ P) :=
  {u | ∃ a, B.W r a ∧ proj P a = u ∧ A (a • x)}

variable {B} {P : Subgroup D} {r : ℕ} {x : X} {A : X → Prop} {u : D ⧸ P} {a : D}

theorem window_mem (ha : B.W r a) (he : proj P a = u) (hx : A (a • x)) :
    u ∈ B.window P r x A := ⟨a,ha,he,hx⟩

theorem window_radius (hu : u ∈ B.window P r x A) : u ∈ (B.meter P).ball 1 r := by
  obtain ⟨a,ha,he,_⟩ := hu
  exact B.radius.mpr ⟨a,ha,he⟩

theorem Flat.test {s : ℕ} (h : B.Flat P s x A) (hr : r ≤ s) (ha : B.W s a)
    (he : proj P a = u) (hu : u ∈ B.window P r x A) : A (a • x) := by
  obtain ⟨b,hb,hb',hx⟩ := hu
  exact (h b a (B.mono hr hb) ha (hb'.trans he.symm)).mp hx

theorem window_mono {r' : ℕ} {A' : X → Prop} (hr : r ≤ r') (h : ∀ y, A y → A' y) :
    B.window P r x A ⊆ B.window P r' x A' := by
  rintro u ⟨a,ha,e,hx⟩
  exact ⟨a,B.mono hr ha,e,h _ hx⟩

theorem window_bound {b k n : ℕ} {d : D} (h : Route B A n (a • x) d)
    (ha : B.W k a) (hr : n + k ≤ r)
    (hb : (B.meter P).boundComp (B.window P r x A) 1 b) :
    (B.meter P).near b (proj P a) (proj P d * proj P a) := by
  apply hb
  apply h.project
  intro w hw hx
  exact ⟨w*a,B.mono hr (word_mul hw ha),map_mul _ _ _,by rwa [mul_smul]⟩

theorem window_shorten {b k n : ℕ} {d : D} (h : Route B A n (a • x) d)
    {i : ℕ} (ha : B.W i a) (hr : n+i ≤ r) {r' : ℕ} (hrr : r ≤ r') (hk' : k+i ≤ r')
    (hf : B.Flat P r' x A)
    (hb : (B.meter P).boundComp (B.window P r x A) 1 b) (hk : B.count b ≤ k) :
    ∃ e, Route B A k (a • x) e ∧ proj P e = proj P d := by
  refine h.shorten (E := B.window P r x A) (u := proj P a) ?_ ?_ (fun _ => @hb _ _) hk
  · intro w hw hx
    exact ⟨w*a,B.mono hr (word_mul hw ha),map_mul _ _ _,by rwa [mul_smul]⟩
  · intro w hw hx
    rw [← mul_smul]
    exact hf.test hrr (B.mono hk' (word_mul hw ha)) (map_mul _ _ _) hx

end Alphabet

end SolvableHyperfinite.Grid
