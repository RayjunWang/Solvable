import SolvableProof.GridBridge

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


open Set

/-- The component of u contains two points farther apart than 2m. -/
def Long {Q : Type*} [MeasurableSpace Q] (D : BorelNear Q)
    (U : Set Q) (m : ℕ) (u : Q) :=
  ∃ v w, D.comp 1 U u v ∧ D.comp 1 U u w ∧ ¬ D.near (m+m) v w

theorem Long.move {Q : Type*} [MeasurableSpace Q] {D : BorelNear Q}
    {U : Set Q} {m : ℕ} {u v : Q} (hl : Long D U m u) (h : D.comp 1 U u v) :
    Long D U m v := by
  obtain ⟨a,b,ha,hb,he⟩ := hl
  exact ⟨a,b,D.comp_trans (D.comp_symm h) ha,D.comp_trans (D.comp_symm h) hb,he⟩

theorem Long.restrict {Q : Type*} [MeasurableSpace Q] {D : BorelNear Q}
    {U V : Set Q} {m : ℕ} {u v : Q} (hl : Long D U m u)
    (h : ∀ a ∈ U, Long D U m a → a ∈ V) (hv : D.comp 1 U u v) : D.comp 1 V u v := by
  rcases hv with ⟨hu,hv⟩
  have hx := h u hu hl
  induction hv with
  | refl => exact D.comp_refl hx
  | @tail a b hab e ih =>
    have hb := h b e.2.1 (hl.move ⟨hu,hab.tail e⟩)
    exact D.comp_trans ih (D.comp_single (D.comp_end ih) hb e.2.2)

variable {F L L' J h U η W : Finset G} {t' M R m j : ℕ}
  {p q : Paint D f S F}

/-- The test count on every component still escaping at the current step. -/
def Growth (B : Alphabet D) (t t' : ℕ) (h : Finset G) (R m : ℕ) (p : Paint D f S F)
    (L U : Finset G) (j : ℕ) :=
  ∀ Y : X → Prop, Reads G f Y → (∀ x, Y x → clear p x) →
    ∀ᶠ V : Finset G in atTop, ∀ x, Good B f t t' h V x → ∀ a, B.W R a →
      Long (B.meter (B.K f t V x)) (B.window (B.K f t V x) R x Y) m (proj _ a) →
        j ≤ (tests f S L U (a • x)).card

theorem growth_next
    (hg : Growth B t t' h R m p L U j) (he : Extends p q)
    (hb : Barrier B t t' h R M q (Ready f S L U L' η) (fun _ => True))
    (hm : M ≤ m) (hl : L ⊆ L') (hu : η ⊆ U)
    (ht : ∀ x d, B.W (M+1) d → tests f S L' η (d • x) ⊆ tests f S J W x) :
    Growth B t t' h R m q J W (j+1) := by
  intro Z hz hclear
  let Z' := fun y => Z y ∧ j ≤ (tests f S L U y).card
  have hr : Reads G f Z' := hz.prop ((tests_r f S L U).comp (fun T => j ≤ T.card)) And
  filter_upwards [hg Z hz (fun x hx => he.clear x (hclear x hx)),
    hb Z' hr (fun x hx => hclear x hx.1)] with V hV hV' x hx a ha hlong
  let P := B.K f t V x
  let D := B.meter P
  let R₀ := B.window P R x Z
  let R₁ := B.window P R x Z'
  have hsub (u : _) (hu : u ∈ R₀) (h : Long D R₀ m u) : u ∈ R₁ := by
    obtain ⟨d,hd,rfl,hz⟩ := hu
    exact ⟨d,hd,rfl,hz,hV x hx d hd h⟩
  by_contra! hsmall
  have hready (d : _) (hd : B.W (M+1) d) (h : Z' (d • a • x)) :
      Ready f S L U L' η (d • a • x) :=
    ready_of_counts hl hu h.2 ((Finset.card_le_card (ht _ d hd)).trans (by omega))
  have bound := hV' x hx a ha trivial hready
  obtain ⟨v,w,hv,hw,hfar⟩ := hlong
  have hlong' : Long D R₀ m (proj P a) := ⟨v,w,hv,hw,hfar⟩
  apply hfar
  exact D.triangle (D.symm m (D.mono hm (bound _ (hlong'.restrict hsub hv))))
    (D.mono hm (bound _ (hlong'.restrict hsub hw)))

theorem growth_finish (hg : Growth B t t' h R m p L U (Fintype.card (↥S × ↥S)+1)) :
    ∀ᶠ V : Finset G in atTop, ∀ x, Good B f t t' h V x →
      (B.meter (B.K f t V x)).boundComp (B.window (B.K f t V x) R x (clear p)) 1 (m+m) := by
  filter_upwards [hg _ (clear_r p) (fun _ h => h)] with V hV x hx u v huv
  let D := B.meter (B.K f t V x)
  obtain ⟨a,ha,hau⟩ := B.radius.mp (window_radius (D.comp_start huv))
  subst u
  by_contra hn
  have hl := hV x hx a ha ⟨_,_,D.comp_refl (D.comp_start huv),huv,hn⟩
  exact (Nat.not_succ_le_self _) (hl.trans (Finset.card_le_univ _))

end SolvableHyperfinite.Grid
