import MetabelianProof.CutLabels
import SolvableProof.GridAlgebra
import SolvableProof.Periods

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite PaletteWord LocalHirschHyperfinite Set Filter
open scoped Classical Pointwise

/-- A bounded search through the interior vertices of a set. The zero
step returns precisely the targets lying in that set. -/
def Search {X : Type*} (R : X → X → Prop) (A : X → Prop) (U : X → Prop) : ℕ → X → Prop
  | 0 => fun x => A x ∧ U x
  | n+1 => fun x => A x ∧ (U x ∨ ∃ y, R x y ∧ Search R A U n y)

variable {X : Type*} {R : X → X → Prop} {A U : X → Prop} {n m : ℕ} {x y : X}

theorem Search.init (ha : A x) (hu : U x) : Search R A U n x := by
  cases n
  · exact ⟨ha,hu⟩
  · exact ⟨ha,Or.inl hu⟩

theorem Search.inside (h : Search R A U n x) : A x := by cases n <;> exact h.1

theorem Search.more (ha : A x) (hr : R x y) (h : Search R A U n y) :
    Search R A U (n+1) x := ⟨ha,Or.inr ⟨y,hr,h⟩⟩

theorem Search.mono (hm : n ≤ m) (h : Search R A U n x) : Search R A U m x := by
  induction n generalizing m x with
  | zero => exact .init h.1 h.2
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rcases h.2 with hx|⟨z,hz,h⟩
      · exact .init h.1 hx
      · exact .more ‹Search R A U (n+1) x›.1 hz (ih (by omega) h)

section Metric
variable [MeasurableSpace X] (M : BorelNear X)

theorem search_connected (A U : Set X) {n : ℕ} {x : X}
    (h : Search (M.near 1) (· ∈ A) (· ∈ U) n x) :
    ∃ y ∈ U, M.comp 1 A x y := by
  induction n generalizing x with
  | zero => exact ⟨x,h.2,M.comp_refl h.1⟩
  | succ n ih =>
    rcases h.2 with hu|⟨z,hz,hs⟩
    · exact ⟨x,hu,M.comp_refl h.1⟩
    · obtain ⟨y,hy,hzy⟩ := ih hs
      exact ⟨y,hy,M.comp_trans (M.comp_single h.1 hs.inside hz) hzy⟩

/-- A decreasing search distance witnesses a different vertex at each step. -/
theorem search_short {A U : Set X} {x y : X} (h : M.comp 1 A x y) (hy : y ∈ U)
    {V : Finset X} (hv : ∀ z, M.comp 1 A x z → z ∈ V) {m : ℕ} (hm : V.card ≤ m) :
    Search (M.near 1) (· ∈ A) (· ∈ U) m x := by
  let T (n : ℕ) := V.filter (fun z => M.comp 1 A x z ∧ Search (M.near 1) (· ∈ A) (· ∈ U) n z)
  have grow (n : ℕ) (hn : ¬ Search (M.near 1) (· ∈ A) (· ∈ U) (n+1) x) :
      (T n).card < (T (n+1)).card := by
    have sub : T n ⊆ T (n+1) := by
      intro z hz
      obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨h₁,h₂,h₃.mono (by omega)⟩
    refine Finset.card_lt_card ⟨sub,?_⟩
    intro bad
    have hx (z : X) (hz : M.comp 1 A x z) : z ∉ T n := by
      rcases hz with ⟨ha,hz⟩
      induction hz with
      | refl => exact fun hx => hn (Finset.mem_filter.mp (sub hx)).2.2
      | @tail u v h e ih =>
        intro hv'
        have hh := (Finset.mem_filter.mp hv').2.2
        exact ih (bad (Finset.mem_filter.mpr ⟨hv u ⟨ha,h⟩,⟨ha,h⟩,
          Search.more e.1 e.2.2 hh⟩))
    exact hx y h (Finset.mem_filter.mpr ⟨hv y h,h,Search.init (M.comp_end h) hy⟩)
  by_contra bad
  have hlen (k : ℕ) (hk : k ≤ m) : k < (T k).card := by
    induction k with
    | zero =>
      exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr
        ⟨hv y h,h,Search.init (M.comp_end h) hy⟩⟩
    | succ k ih =>
      have h' := grow k (fun he => bad (he.mono hk))
      exact Nat.lt_of_le_of_lt (ih (by omega)) h'
  exact (Nat.not_lt_of_ge ((Finset.card_le_card (Finset.filter_subset _ _)).trans hm))
    (hlen _ le_rfl)

end Metric

variable {D : Type*} [CommGroup D] [Countable D]

/-- A symmetric alphabet for a finitely generated abelian group. -/
structure Alphabet (D : Type*) [CommGroup D] where
  letters : Finset D
  inv : ∀ ⦃g⦄, g ∈ letters → g⁻¹ ∈ letters
  gen : Subgroup.closure (letters : Set D) = ⊤

namespace Alphabet

variable (B : Alphabet D) {P : Subgroup D}

abbrev W (r : ℕ) (d : D) := IsWord B.letters r d
abbrev F (r : ℕ) := ball B.letters r
abbrev count (r : ℕ) := (B.F r).card

theorem mono {r s : ℕ} {g : D} (h : r ≤ s) : B.W r g → B.W s g :=
  word_mono (fun _ hx => hx) h

theorem inverse {r : ℕ} {g : D} (h : B.W r g) : B.W r g⁻¹ := word_inv B.inv h

theorem mem {r : ℕ} {d : D} : d ∈ B.F r ↔ B.W r d := mem_ball _ _ _

abbrev proj (P : Subgroup D) : D →* D ⧸ P := QuotientGroup.mk' P

scoped instance qCountable (P : Subgroup D) : Countable (D ⧸ P) :=
  Function.Surjective.countable (QuotientGroup.mk'_surjective P)

scoped instance qMeasurableSpace (P : Subgroup D) : MeasurableSpace (D ⧸ P) := ⊤

def meter (B : Alphabet D) (P : Subgroup D) : BorelNear (D ⧸ P) := by
  haveI : MeasurableSingletonClass (D ⧸ P) := ⟨fun _ => trivial⟩
  haveI : MeasurableConstSMul D (D ⧸ P) := ⟨fun _ => measurable_of_countable _⟩
  exact wordNear B.letters B.inv

theorem near_iff {u v : D ⧸ P} {r : ℕ} :
    (B.meter P).near r u v ↔ ∃ d, B.W r d ∧ proj P d * u = v := by
  simp only [meter,wordNear_near_iff]
  rfl

theorem radius {v : D ⧸ P} {r : ℕ} :
    v ∈ (B.meter P).ball 1 r ↔ ∃ d, B.W r d ∧ proj P d = v := by
  change (B.meter P).near r 1 v ↔ _
  simp only [near_iff,mul_one]

theorem short {A U : Set (D ⧸ P)} {u v : D ⧸ P} {b k : ℕ}
    (h : (B.meter P).comp 1 A u v) (hu : v ∈ U)
    (hb : ∀ z, (B.meter P).comp 1 A u z → (B.meter P).near b u z)
    (hk : B.count b ≤ k) : Search ((B.meter P).near 1) (· ∈ A) (· ∈ U) k u := by
  refine search_short _ h hu (V := (B.F b).image (fun d => proj P d * u)) ?_
    (Finset.card_image_le.trans hk)
  intro z hz
  obtain ⟨d,hd,he⟩ := B.near_iff.mp (hb z hz)
  exact Finset.mem_image.mpr ⟨d,B.mem.mpr hd,he⟩

end Alphabet

end SolvableHyperfinite.Grid
