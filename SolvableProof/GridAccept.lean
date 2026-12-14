import SolvableProof.GridStage

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {Z : X → Prop} {h V W : Finset G} {t' i k : ℕ} {x : X} {d : D}

def Accept (B : Alphabet D) (f : X → Y) (t t' : ℕ) (h V : Finset G) (i k : ℕ)
    (Z : X → Prop) (x : X) :=
  dim (B.K f t V x) = i ∧
  ∀ a, Route B Z k x a → spanQ (B.K f t' h (a • x)) ≤ spanQ (B.K f t V x)

theorem reads_accept (B : Alphabet D) (f : X → Y) (t t' : ℕ) (h V : Finset G) (i k : ℕ)
    (hr : Reads G f Z) : Reads G f (Accept B f t t' h V i k Z) := by
  have hp := reads_pi (u := fun x (a : B.F k) => B.K f t' h (a.val • x))
    (fun a => (B.k_reads f t' h).move a.val.val)
  refine reads_lift ((B.k_reads f t V).pair ((reads_route B hr k).pair hp)) ?_
  intro x y he
  obtain ⟨he₁,he₂,he₃⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  unfold Accept
  rw [he₁,he₂]
  refine propext (and_congr_right (fun _ => forall_congr' (fun a =>
    forall_congr' (fun ha => ?_))))
  have h₁ : B.K f t' h (a • x) = B.K f t' h (a • y) := congrFun he₃ ⟨a,B.mem.mpr ha.word⟩
  rw [h₁]

theorem Accept.good (hx : Accept B f t t' h V i k Z x) (hz : Z x) :
    Good B f t t' h V x := by simpa [Good] using hx.2 1 (Route.refl hz)

theorem more_periods (B : Alphabet D) (t' k : ℕ) (f : X → Y) (W : Finset G) :
    ∀ᶠ h : Finset G in atTop, ∀ x (d : D), B.W k d → B.K f t' h (d • x) ≤ B.K f t' W x := by
  filter_upwards [k_moves B k f W] with h hv x d hd
  apply Subgroup.closure_mono
  intro a ha
  obtain ⟨hw,hh⟩ := B.small_mem.mp ha
  have ht := hv _ _ (B.inverse hd) a hh
  refine B.small_mem.mpr ⟨hw,?_⟩
  change Agree f W (a.val • d.val⁻¹ • d.val • x) (d.val⁻¹ • d.val • x) at ht
  rwa [inv_smul_smul] at ht

theorem gain [Group.FG D] (hi : i ≤ dim (B.K f t V x))
    (ht : t ≤ t') (hV : h ⊆ V)
    (hm : ∀ x (d : D), B.W k d → B.K f t' h (d • x) ≤ B.K f t' W x)
    (hx : ¬ Accept B f t t' h V i k Z x) :
    i+1 ≤ dim (B.K f t' W x) := by
  have hk : B.K f t V x ≤ B.K f t' W x := by
    have htr := hm x 1 (word_one _ _)
    rw [one_smul] at htr
    exact (B.k_mono ht hV).trans htr
  have hl := spanQ_mono hk
  have hg := dim_mono hl
  by_contra! hn
  apply hx
  refine ⟨by omega,?_⟩
  intro a ha
  rw [spanQ_eq hl (by omega)]
  exact spanQ_mono (hm x a ha.word)

theorem Accept.transfer [Group.FG D] (hx : Accept B f t t' h V i k Z x)
    (ht : t ≤ t') (hV : h ⊆ V) (sh : ShortAt B f t t' h V k Z x)
    (hd : B.W 1 d) (hz : Z x) (hz' : Z (d • x))
    (hi : i ≤ dim (B.K f t V (d • x))) :
    Accept B f t t' h V i k Z (d • x) := by
  have h (a : D) (ha : Route B Z k (d • x) a) :
      spanQ (B.K f t' h (a • d • x)) ≤ spanQ (B.K f t V x) := by
    obtain ⟨w,hw,_,he⟩ := sh _ (Route.extend hz hd ha)
    rw [← mul_smul,← he]
    exact hx.2 w hw
  have hle : spanQ (B.K f t V (d • x)) ≤ spanQ (B.K f t V x) := by
    refine (spanQ_mono (B.k_mono ht hV)).trans ?_
    simpa using h 1 (Route.refl hz')
  have hi' := hx.1
  have he := spanQ_eq hle (hi'.le.trans hi)
  exact ⟨le_antisymm ((dim_mono hle).trans hi'.le) hi,fun a ha => (h a ha).trans he.ge⟩

def Values (B : Alphabet D) (f : X → Y) (k : ℕ) (Z : X → Prop) (x : X) : Set Y :=
  {y | ∃ a, Route B Z k x a ∧ f (a • x) = y}

theorem values_r (B : Alphabet D) (f : X → Y) (k : ℕ) (hr : Reads G f Z) :
    Reads G f (Values B f k Z) := by
  have h := reads_pi (u := fun x (a : B.F k) => f (a.val • x))
    (fun a => (reads_id G f).move a.val.val)
  refine reads_lift ((reads_route B hr k).pair h) ?_
  intro x y he
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  ext z
  simp only [Values,Set.mem_ofPred_eq,he₁]
  refine exists_congr (fun a => and_congr_right (fun ha => ?_))
  rw [show f (a • x) = f (a • y) from congrFun he₂ ⟨a,B.mem.mpr ha.word⟩]

theorem value_subset (sh : ShortAt B f t t' h V k Z x) (hz : Z x) (hd : B.W 1 d) :
    Values B f k Z (d • x) ⊆ Values B f k Z x := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨w,hw,he,_⟩ := sh _ (Route.extend hz hd ha)
  exact ⟨w,hw,by rw [he,mul_smul]⟩

theorem choose_value (B : Alphabet D) (f : X → Y) (k : ℕ) (hr : Reads G f Z) :
    ∃ r : X → D, Reads G f r ∧ (∀ x, B.W k (r x)) ∧
      ∀ x y, Z x → Z y → Values B f k Z x = Values B f k Z y →
        f (r x • x) = f (r y • y) := by
  let chosen (U : Set Y) (z : Y) : Prop := ∀ h : U.Nonempty, z = h.choose
  have h (x : X) : ∃ a : B.F k, chosen (Values B f k Z x) (f (a.val • x)) := by
    by_cases hu : (Values B f k Z x).Nonempty
    · obtain ⟨a,ha,he⟩ := hu.choose_spec
      exact ⟨⟨a,B.mem.mpr ha.word⟩,fun _ => he⟩
    · exact ⟨⟨1,B.mem.mpr (word_one _ _)⟩,fun he => (hu he).elim⟩
  obtain ⟨u,hu,hc⟩ := reads_choose
    (p := fun x (a : B.F k) => chosen (Values B f k Z x) (f (a.val • x)))
    (fun a => ((values_r B f k hr).pair ((reads_id G f).move a.val.val)).comp
      (fun z => chosen z.1 z.2)) h
  refine ⟨_,hu.comp Subtype.val,fun x => B.mem.mp (u x).property,?_⟩
  intro x y hx hy he
  have hn : (Values B f k Z x).Nonempty := ⟨_,1,Route.refl hx,rfl⟩
  have he' := hc y
  rw [← he] at he'
  exact (hc x hn).trans (he' hn).symm

end SolvableHyperfinite.Grid
