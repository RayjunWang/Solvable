import SolvableProof.GridSchedule

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {T r t' : ℕ} {U V h : Finset G}

namespace Bridge

variable (E : Bridge B S C)

def Enough (T t' : ℕ) :=
  ∀ s : S, ∀ K ∈ C.possibilities T, ∃ Z : Finset D, Z ⊆ B.F t' ∧
    Subgroup.closure (Z : Set D) = K.comap (E.e s)

theorem enough [Group.FG D] (T : ℕ) : ∀ᶠ t' : ℕ in atTop, E.Enough T t' := by
  apply eventually_all.mpr
  intro s
  apply (eventually_all_finset _).mpr
  intro K _
  obtain ⟨Z,hZ⟩ := subgroup_fg (K.comap (E.e s))
  obtain ⟨l,hl⟩ := finite_word_bound B.letters B.inv B.gen Z
  filter_upwards [eventually_ge_atTop l] with t ht
  exact ⟨Z,fun g hg => B.mem.mpr (B.mono ht (hl g hg)),hZ⟩

theorem equation {s : S} {a : H} {d : D} {z x : X}
    (he : a.val • z = s.val • d • x) (g : D) :
    (E.e s g).val • z = (a.val⁻¹*s.val*d.val) • g.val • x := by
  have eq : z = a.val⁻¹ • s.val • d • x := by rw [← he,inv_smul_smul]
  rw [eq]
  change (E.e s g).val • (a⁻¹ : H).val • _ = _
  rw [← mul_smul,← Subgroup.coe_mul,mul_comm,Subgroup.coe_mul,mul_smul]
  rw [E.act]
  have eqd : g • d • x = d • g • x := by rw [← mul_smul,mul_comm,mul_smul]
  rw [eqd,Subgroup.coe_inv,mul_smul,mul_smul]
  rfl

def Lower (T t' N r : ℕ) (f : X → Y) (h μ : Finset G) :=
  ∀ V : Finset G, μ ⊆ V → ∀ x (s : S) d, B.W r d → ∀ a, C.W (2*N) a →
    ∀ z, a.val • z = s.val • d • x →
      (C.K f T V z).comap (E.e s) ≤ B.K f t' h x

theorem lower (ht : E.Enough T t') (N r : ℕ) (f : X → Y) (h : Finset G) :
    ∀ᶠ μ : Finset G in atTop, E.Lower T t' N r f h μ := by
  have hm : ∀ᶠ μ : Finset G in atTop, ∀ s : S, ∀ d ∈ B.F r, ∀ a ∈ C.F (2*N),
      ∀ (z : X) (g : D), B.W t' g → E.e s g ∈ C.K f T μ z →
        Agree f h ((a.val⁻¹*s.val*d.val)⁻¹ • (E.e s g).val • z)
          ((a.val⁻¹*s.val*d.val)⁻¹ • z) := by
    apply eventually_all.mpr
    intro s
    apply (eventually_all_finset _).mpr
    intro d _
    apply (eventually_all_finset _).mpr
    intro a _
    obtain ⟨W,hW⟩ := (agree_move f h (a.val⁻¹*s.val*d.val)⁻¹).exists
    filter_upwards [controls_sublist H.subtype f W (C.F T) ((B.F t').image (E.e s))]
      with μ hv z g hg he
    exact hW _ _ (hv _ (Finset.mem_image_of_mem _ (B.mem.mpr hg)) z he)
  filter_upwards [hm] with μ hμ V hV x s d hd a ha z he
  obtain ⟨Z,hZ,hZ'⟩ := ht s _ (C.k_mem f T V z)
  rw [← hZ']
  apply (Subgroup.closure_le _).mpr
  intro g hg
  have hge : E.e s g ∈ C.K f T V z := by
    change g ∈ (C.K f T V z).comap (E.e s)
    rw [← hZ']
    exact Subgroup.subset_closure hg
  have hgw := B.mem.mp (hZ hg)
  have hh := hμ s d (B.mem.mpr hd) a (C.mem.mpr ha) z g hgw (C.k_mono le_rfl hV hge)
  have he' : (a.val⁻¹*s.val*d.val) • x = z := by
    rw [mul_smul,mul_smul]
    change a.val⁻¹ • s.val • d • x = z
    rw [← he,inv_smul_smul]
  rw [E.equation he g,inv_smul_smul,← he',inv_smul_smul] at hh
  exact Subgroup.subset_closure (B.small_mem.mpr ⟨hgw,hh⟩)

theorem upper (ht : t ≤ T) (N r : ℕ) (f : X → Y) (V : Finset G) :
    ∀ᶠ W : Finset G in atTop, ∀ x (s : S) d, B.W r d → ∀ a, C.W (2*N) a →
      ∀ z, a.val • z = s.val • d • x →
        B.K f t W x ≤ (C.K f T V z).comap (E.e s) := by
  have hm : ∀ᶠ W : Finset G in atTop, ∀ s : S, ∀ d ∈ B.F r, ∀ a ∈ C.F (2*N),
      ∀ x y, Agree f W x y →
        Agree f V ((a.val⁻¹*s.val*d.val) • x) ((a.val⁻¹*s.val*d.val) • y) :=
    eventually_all.mpr (fun _ => (eventually_all_finset _).mpr (fun _ _ =>
      (eventually_all_finset _).mpr (fun _ _ => agree_move _ _ _)))
  filter_upwards [hm] with W hW x s d hd a ha z he
  apply (Subgroup.closure_le _).mpr
  intro g hg
  obtain ⟨hw,hh⟩ := B.small_mem.mp hg
  have hu := hW s d (B.mem.mpr hd) a (C.mem.mpr ha) _ _ hh
  have he' : (a.val⁻¹*s.val*d.val) • x = z := by
    rw [mul_smul,mul_smul]
    change a.val⁻¹ • s.val • d • x = z
    rw [← he,inv_smul_smul]
  rw [← E.equation he g,he'] at hu
  exact Subgroup.subset_closure (C.small_mem.mpr ⟨E.word s (B.mono ht hw),hu⟩)

end Bridge

theorem View.valid {v : View E K N f eligible} (ht : t ≤ T)
    (hl : E.Lower T t' N r f h U) (hu : U ⊆ V)
    (he : ∀ z, v.Z z → C.K f T V z = K) :
    v.Valid t t' h r := by
  filter_upwards [E.upper ht N r f V] with W hw x hg s d hd a ha z hz hEq
  rw [← he z hz]
  exact ⟨hw x s d hd a ha z hEq,(spanQ_mono (hl V hu x s d hd a ha z hEq)).trans hg⟩

end SolvableHyperfinite.Grid
