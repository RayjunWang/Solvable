import SolvableProof.Scene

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

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable {P R : I → Finset Γ} {c : I → ℕ}
  {q N : ℕ} {M : Set (Subgroup Γ)} {x y : X} {g w v : Γ}

namespace Scene

variable (Z : Scene c P R M) (W : Transfer D 0 N Z.F) (b : Bool)

def name (x : X) : Name Γ Z.q := ⟨fun g => Z.code (fun s => W.color b s.val (g • x))⟩

theorem name_bm (v : Γ) : Measurable (fun x => Z.name W b x v) :=
  count_map (measurable_pi_lambda _ (fun s : Z.B => (W.bm_color b s.val).comp
    (measurable_const_smul v))) Z.code

theorem agree (hx : W.good b x) (h : D.Move N x g y) (hg : g ∈ Z.F) (hv : v ∈ Z.C) :
    Z.name W b y v = Z.name W b x (v*g) ∧ W.read b (v • y) = W.read b ((v*g) • x) := by
  refine ⟨?_,by rw [mul_smul]; exact (W.same b hx h hg (Z.centers hv) (Z.colors Z.one)).1⟩
  apply congrArg Z.code
  funext s
  rw [mul_smul]
  exact (W.same b hx h hg (Z.centers hv) (Z.colors s.property)).2

theorem by_test (hs : w*v⁻¹ ∈ Z.B) (e : Z.name W b x v = Z.name W b x w) :
    W.read b (v • x) = W.read b (w • x) := by
  have h : W.color b (w*v⁻¹) (v • x) = W.color b (w*v⁻¹) (w • x) :=
    congrFun (Z.code.injective e) ⟨_,hs⟩
  have he : (w*v⁻¹) • v • x = w • x := by simp [mul_smul]
  exact (W.works b _ _ (by rwa [he])).trans (congrArg (W.read b) he)

def At (D : Sys Γ X) (N : ℕ) (x : X) :=
  ∀ g ∈ Z.F, g ∈ D.K x → D.Move N x g x

theorem valid (hx : W.good b x) (h : Z.At D N x) :
    ∃ z, Valid (D.K x) Z.B z ∧ ∀ v ∈ Z.H, z v = Z.name W b x v := by
  apply extend_one _ Z.symm Z.enough Z.H Z.C Z.sub' Z.near
  · intro v hv w hw he
    have hg := Z.words v hv w hw
    simpa only [mul_inv_cancel_left] using (Z.agree W b hx (h _ hg he) hg hv).1
  intro s hs v hv he
  have eq := Z.by_test W b (w := s*v) (by simpa using hs) he
  have hh := (W.bound b eq).shift v⁻¹
  rw [inv_smul_smul,←mul_smul] at hh
  exact (show D.Move _ x _ x from ⟨D.refl,hh⟩).goes

def selects (i : I) (j : Fin (c i)) (x : X) := (Z.a.a i j).useAt (Z.name W b x)

def representative (i : I) (j : Fin (c i)) (x : X) := (Z.a.a i j).rep (Z.name W b x)

def reading (i : I) (j : Fin (c i)) (x : X) :=
  W.read b (Z.representative W b i j x • x)

theorem separates (i : I) (j : Fin (c i)) (hx : W.good b x) (hr : Z.At D N x)
    (hm : D.K x ∈ M) (h : D.Move N x g y) (hg : g ∈ P i)
    (e : Z.selects W b i j x) (e' : Z.selects W b i j y) :
    Z.reading W b i j x = Z.reading W b i j y := by
  obtain ⟨z,hz,he⟩ := Z.valid W b hx hr
  let v := Z.representative W b i j x
  let w := Z.representative W b i j y
  have hv : v ∈ R i := Z.a.mem _ _ _ e
  have hw : w ∈ R i := Z.a.mem _ _ _ e'
  have h₁ := Z.query i j z (Z.name W b x) (fun u hu => he _ (Z.sub hu))
  have hg' := Z.shifts _ hg
  have h₂ := Z.query i j (g • z) (Z.name W b y) (by
    intro u hu
    exact (he _ (Z.moves i u hu _ hg)).trans
      (Z.agree W b hx h hg' (Z.sub' (Z.sub hu))).1.symm)
  have eq : z v = z (w*g) := by
    have ht := Z.a.ok i j _ hm z hz g (h₁.1.mpr e) (h₂.1.mpr e') hg
    rwa [h₁.2,h₂.2] at ht
  have hh := (he v (Z.sub (Z.mem i hv))).symm.trans
    (eq.trans (he _ (Z.moves i w (Z.mem i hw) g hg)))
  exact (Z.by_test W b (Z.ratios i v hv w hw g hg) hh).trans
    (Z.agree W b hx h hg' (Z.sub' (Z.sub (Z.mem i hw)))).2.symm

end Scene

end SolvableHyperfinite.Charts
