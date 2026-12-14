import SolvableProof.Combine

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

namespace Sys

def K (D : Sys Γ X) (x : X) : Subgroup Γ where
  carrier := {g | D.Goes x g x}
  one_mem' := Goes.refl D x
  mul_mem' := fun a b => Goes.join b a
  inv_mem' := fun h => Goes.rev h

theorem mem_K (x : X) (g : Γ) : g ∈ D.K x ↔ D.Goes x g x := Iff.rfl

def Home.Heights (H : Home D) (V : X → Prop) :=
  ∀ (g : Γ) (m : ℕ) (x : X), ∃ b, ∀ y, H.row m x y → V y → g ∈ D.K y → D.Move b y g y

def Home.Lists (H : Home D) (V : X → Prop) (π : Γ →* J) :=
  ∀ (u : J) (m : ℕ) (x : X), ∃ F : Finset Γ, ∀ y, H.row m x y → V y →
    u ∈ (D.K y).map π → ∃ g ∈ F, g ∈ D.K y ∧ π g = u

variable [Countable Γ] [MeasurableEq X]

theorem Home.tag_of {ι : Type*} [Finite ι] (H : Home D) (m : ℕ) (Z : ι → X → ℕ → Prop)
    (hb : ∀ g n, BM fun x => Z g x n)
    (h : ∀ g k x, ∃ b, ∀ y, H.row k x y → Z g y b)
    (hu : ∀ g x b c, Z g x b → b ≤ c → Z g x c) :
    ∃ t : H.Tag m, ∀ x g, Z g x (t x) := by
  letI := Fintype.ofFinite ι
  let a (g : ι) (x : X) := first (Z g x)
  have ha (g : ι) : H.Adm (a g) := by
    refine ⟨first_meas (fun n => hb g n),fun k x => ?_⟩
    obtain ⟨b,hb'⟩ := h g k x
    exact ⟨b,fun y e => first_le (hb' y e)⟩
  have h' := Home.Adm.sup Finset.univ ha
  refine ⟨h'.tag m,fun x g => ?_⟩
  have hs : ∃ b, Z g x b := by
    obtain ⟨b,hb'⟩ := h g m x
    exact ⟨b,hb' x ((H.row m).refl x)⟩
  exact hu g x _ _ (first_spec hs)
    ((Finset.le_sup (f := fun i => a i x) (Finset.mem_univ g)).trans (h'.above m x))

theorem Home.Heights.tag (h : H.Heights V) (hv : BM V) (m : ℕ) (C : Finset Γ) :
    ∃ t : H.Tag m, ∀ x, V x → ∀ g ∈ C, g ∈ D.K x → D.Move (t x) x g x := by
  obtain ⟨t,ht⟩ := H.tag_of m (fun (g : C) x b => V x → g.val ∈ D.K x → D.Move b x g.val x)
    (fun g n => hv.imp (((D.br_goes g.val).pull measurable_id measurable_id).imp
      ((D.br_move n g.val).pull measurable_id measurable_id)))
    (fun g => h g.val) (fun _ _ _ _ h hb hy hk => (h hy hk).mono hb)
  exact ⟨t,fun x e g hg => ht x ⟨g,hg⟩ e⟩

theorem Home.Lists.tag (h : H.Lists V (ρ.comp φ)) (hv : BM V) (m : ℕ)
    (L : ProperIntegerLength G) (C : Finset J) :
    ∃ t : H.Tag m, ∀ x, V x → ∀ b, t x ≤ b →
      Charts.Returns ρ L b C ((D.K x).map φ) := by
  let P (u : J) (x : X) := u ∈ (D.K x).map (ρ.comp φ)
  let Z (u : J) (x : X) (b : ℕ) := V x → P u x →
    ∃ g, g ∈ D.K x ∧ (ρ.comp φ) g = u ∧ L.len (φ g) ≤ b
  have hb (u : J) (b) : BM (fun x => Z u x b) := by
    have hp : BM (P u) := BM.ex (r := fun x g => g ∈ D.K x ∧ (ρ.comp φ) g = u)
      (fun g => ((D.br_goes g).pull measurable_id measurable_id).conj (BM.const _))
    exact hv.imp (hp.imp (BM.ex (fun g =>
      ((D.br_goes g).pull measurable_id measurable_id).conj (BM.const _))))
  have hw (u : J) (k : ℕ) (x : X) : ∃ b, ∀ y, H.row k x y → Z u y b := by
    obtain ⟨F,hF⟩ := h u k x
    refine ⟨F.sup (L.len ∘ φ),fun y e hy hP => ?_⟩
    obtain ⟨g,hg,hg',he⟩ := hF _ e hy hP
    exact ⟨g,hg',he,Finset.le_sup (f := L.len ∘ φ) hg⟩
  have hu (u : J) (x b c) (hh : Z u x b) (hc : b ≤ c) : Z u x c := by
    intro hx hP
    obtain ⟨g,hg,e,hl⟩ := hh hx hP
    exact ⟨g,hg,e,hl.trans hc⟩
  let f (p : C × C) := p.1.val⁻¹*p.2.val
  obtain ⟨t,ht⟩ := H.tag_of m (fun p => Z (f p)) (fun p => hb _) (fun p => hw _) (fun p => hu _)
  refine ⟨t,fun x hx b hle v hv w hw hK => ?_⟩
  rw [Subgroup.map_map] at hK
  obtain ⟨g,hg,e,hl⟩ := ht x (⟨v,hv⟩,⟨w,hw⟩) hx hK
  exact ⟨φ g,⟨g,hg,rfl⟩,e,hl.trans hle⟩

end Sys
end SolvableHyperfinite
