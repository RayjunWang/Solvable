import SolvableProof.Old

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

open PaletteBox Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

variable {W : Layout ρ L B C n} {F S V Y T : Finset G}

namespace Station

variable (a : Station W F S V Y T q)

theorem extra (i : Fin (Grid.size W.D)) :
    ∃ b : Piece G q, (∀ x, b.useAt x ↔ ∃ w ∈ W.U, a.use x w i) ∧
      (∀ x, b.useAt x → b.rep x ∈ Y * W.liftSites) ∧
      ∀ x g, b.On S x g := by
  let p := a.rule.extra i
  let U := insert 1 W.U
  letI : Nonempty U := ⟨⟨1,Finset.mem_insert_self _ _⟩⟩
  let h (x : Name G q) (w : U) := w.val ∈ W.U ∧ a.use x w.val i
  have hr (w : U) : Reads G Name.see (fun x => h x w) :=
    (reads_const _ _ _).prop (a.scans.trans (p.sr.move (W.σ w.val))) And
  have hr' := reads_ex (u := h) hr
  obtain ⟨f,hf,hf'⟩ := reads_choose (p := fun x w => (∃ v, h x v) → h x w)
    (fun w => hr'.prop (hr w) (fun q r => q → r)) (by
      intro x
      by_cases e : ∃ v, h x v
      · exact ⟨e.choose,fun _ => e.choose_spec⟩
      · exact ⟨Classical.arbitrary U,fun he => (e he).elim⟩)
  let d (x : Name G q) := W.σ (f x).val
  let r (x : Name G q) := p.rep (d x • x) * d x
  have rr : Reads G Name.see r := by
    have h₁ := reads_shift (g := fun w : U => W.σ w.val) hf (a.scans.trans p.rr)
    exact (h₁.pair (hf.comp (fun w => W.σ w.val))).comp (fun t => t.1*t.2)
  let b : Piece G q := ⟨fun x => ∃ w, h x w,r,hr',rr⟩
  refine ⟨b,?_,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨w,hw,he⟩
      exact ⟨w.val,hw,he⟩
    · rintro ⟨w,hw,he⟩
      exact ⟨⟨w,Finset.mem_insert_of_mem hw⟩,hw,he⟩
  · intro x hx
    obtain ⟨hw,he⟩ := hf' x hx
    exact Finset.mul_mem_mul (p.inList _ he) (Finset.mem_image_of_mem _ hw)
  intro x g hx hy hg
  have h₁ := hf' x hx
  have h₂ := hf' (g • x) hy
  have hm : d (g • x)*g*(d x)⁻¹ ∈ W.across S := W.in_across h₂.1 h₁.1 hg
  have he : (d (g • x)*g*(d x)⁻¹) • d x • x = d (g • x) • g • x :=
    by simp [mul_smul]
  have h₃ := p.same (d x • x) _ hm h₁.2
  rw [he] at h₃
  have h₄ : Name.see (p.rep (d x • x) • d x • x) =
      Name.see (p.rep (d (g • x) • g • x) • d (g • x) • g • x) :=
    congrArg Prod.snd (h₃ h₂.2)
  change x (r x) = x (r (g • x)*g)
  simpa only [r,←mul_smul,Name.shift,mul_assoc] using h₄

end Station

end SolvableHyperfinite.Charts
