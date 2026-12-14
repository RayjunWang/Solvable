import SolvableProof.Periods

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite PaletteWord Filter
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [MulAction G X] {H : Subgroup G} [IsMulCommutative H]

def netSize (C : Finset H) := (12 * max 1 C.card + 1)^C.card + 1

/-- The low test recognizes short returns. The high test makes every finitely
prescribed consequence of the generating returns visible to the algorithm. -/
def Stable (C : Finset H) (t N : ℕ) (f : X → Y) (μ V : Finset G) (z : X) :=
  (periods H.subtype f (ball C (20*N)) μ z : Set H) ⊆
    Subgroup.closure (periods H.subtype f (ball C t) V z : Set H)

structure Net (C : Finset H) (N : ℕ) (f : X → Y) (μ : Finset G) where
  mark : X → Prop
  code : X → ℕ
  col : X → ℕ
  mark_r : Reads G f mark
  code_r : Reads G f code
  col_r : Reads G f col
  covers : ∀ x, ∃ a : H, IsWord C N a ∧ mark (a.val • x)
  detects : ∀ z w, code z = code w → f z = f w
  moves : ∀ x (a b : H), IsWord C (6*N) a → IsWord C (6*N) b →
    code (a.val • x) = code (b.val • x) → Agree f μ ((b*a⁻¹).val • x) x
  sep : ∀ z w, mark z → mark w → ∀ d : H, IsWord C (6*N) d → d.val • z = w →
    col z = col w → code z = code w

theorem stable_reads (C : Finset H) (t N : ℕ) (f : X → Y) (μ V : Finset G) :
    Reads G f (Stable C t N f μ V) :=
  ((reads_periods H.subtype f (ball C (20*N)) μ).pair
    (reads_periods H.subtype f (ball C t) V)).comp
    (fun z => (z.1 : Set H) ⊆ Subgroup.closure (z.2 : Set H))

theorem make_net [Finite Y] (C : Finset H) (hc : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C)
    (t N : ℕ) (f : X → Y) (μ : Finset G) :
    ∃ u : Net C N f μ, ∀ᶠ V : Finset G in atTop, ∀ z, Stable C t N f μ V z →
      u.col z < netSize C := by
  obtain ⟨L,h1,hL⟩ := ((eventually_ge_atTop ({1} : Finset G)).and
    (agree_moves f μ ((ball C (6*N)).image H.subtype))).exists
  let Z := ↥L → Y
  letI := Fintype.ofFinite Z
  let e := Fintype.equivFin Z
  let name := pattern f L
  let code := fun x => (e (name x)).val
  have heq (x y : X) (h : code x = code y) : Agree f L x y :=
    pattern_eq.mp (e.injective (Fin.ext h))
  have hdet (x y) (h : code x = code y) : f x = f y :=
    (heq x y h).eq (h1 (by simp : (1:G) ∈ ({1} : Finset G)))
  have hmv (x : X) (a b : H) (ha : IsWord C (6*N) a) (_ : IsWord C (6*N) b)
      (h : code (a.val • x) = code (b.val • x)) : Agree f μ ((b*a⁻¹).val • x) x := by
    have hi : a⁻¹ ∈ ball C (6*N) := (mem_ball _ _ _).mpr (word_inv hc ha)
    have hr := hL _ (Finset.mem_image_of_mem H.subtype hi) _ _ (heq _ _ h).symm
    change Agree f μ (H.subtype a⁻¹ • H.subtype b • x) (H.subtype a⁻¹ • H.subtype a • x) at hr
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm a⁻¹ b, inv_mul_cancel,
      map_one, one_smul] at hr
    exact hr
  have hi (n : ℕ) (g : H) (hg : g ∈ ball C n) : g⁻¹ ∈ ball C n :=
    (mem_ball _ _ _).mpr (word_inv hc ((mem_ball _ _ _).mp hg))
  obtain ⟨P,hp,hcov,hsep⟩ := local_net (ball C N)
    ((mem_ball _ _ _).mpr (word_one C N)) (hi N) (reads_id H name)
  obtain ⟨v,hv,hcol,hcard⟩ := local_greedy (ball C (6*N)) P (hi _) hp (reads_id H name)
  have hn := reads_pattern f L
  have hv' := hn.trans (Reads.of_subgroup hv)
  refine ⟨⟨P,code,v,hn.trans (Reads.of_subgroup hp),hn.comp (fun z => (e z).val),hv',?_,
    hdet,hmv,?_⟩,?_⟩
  · intro x
    obtain ⟨a,ha,hx⟩ := hcov x
    exact ⟨a,(mem_ball _ _ _).mp ha,hx⟩
  · intro z w hz hw d hd he hy
    exact congrArg (fun a => (e a).val)
      (hcol z w hz hw ⟨d,(mem_ball _ _ _).mpr hd,he⟩ hy)
  obtain ⟨W,hW⟩ := hv'.controls.exists
  obtain ⟨J,hJ⟩ := (agree_moves f W ((ball C (6*N)).image H.subtype)).exists
  filter_upwards [controls_sublist H.subtype f J (ball C t) (ball C (20*N))]
    with V hV z hstable
  apply Nat.lt_succ_of_le
  apply (hcard z).trans
  apply image_card_of_sep
  intro D hD inj
  apply Cut.word_packing hc N z D
  · intro y hy
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hD hy)).1
    exact ⟨a,(mem_ball _ _ _).mp ha,he⟩
  · intro y hy w hw hn'
    apply inj hy hw
    obtain ⟨hy',py⟩ := Finset.mem_filter.mp (hD hy)
    obtain ⟨hw',pw⟩ := Finset.mem_filter.mp (hD hw)
    obtain ⟨g,hg,he⟩ := hn'
    have hseed := hsep y w py pw ⟨g,(mem_ball _ _ _).mpr hg,he⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw'
    have ha' := (mem_ball _ _ _).mp ha
    have hb' := (mem_ball _ _ _).mp hb
    have hword := word_mono (fun _ h => h) (by omega : 6*N+6*N ≤ 20*N)
      (word_mul hb' (word_inv hc ha'))
    have hm := (mem_ball _ _ _).mpr hword
    have hh := hmv z a b ha' hb' (congrArg (fun a => (e a).val) hseed)
    have ht := hV _ hm z (hstable ((mem_periods _).mpr ⟨hm,hh⟩))
    have he' := hJ _ (Finset.mem_image_of_mem H.subtype ha) _ _ ht
    rw [← mul_smul, ← map_mul,mul_left_comm, mul_inv_cancel, mul_one] at he'
    exact (hW _ _ he').symm

end SolvableHyperfinite.Grid
