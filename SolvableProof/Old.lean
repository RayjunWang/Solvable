import SolvableProof.Compare

set_option autoImplicit false
set_option maxHeartbeats 1300000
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

variable {F S V Y T : Finset G}
variable {P R : I → Finset J} {c : I → ℕ} {M : Set (Subgroup J)}

namespace Focus

variable (Z : Focus c P R M) {W : Layout ρ L Z.B Z.C n}
  (a : Station W F S V Y T q) (i : I) (j : Fin (c i))

def site (x : Name G q) := (Z.a.a i j).rep (a.reduced x)

def opens (x : Name G q) := (Z.a.a i j).useAt (a.reduced x)

theorem local_data : Reads G Name.see (fun x => (Z.opens a i j x,Z.site a i j x)) := by
  have h := reads_pi (u := fun x (v : Z.U) => a.reduced x v.val) (fun v => a.reduced_r _)
  apply reads_lift h
  intro x y e
  obtain ⟨es,er⟩ := Z.query i j (a.reduced x) (a.reduced y)
    (fun v hv => congrFun e ⟨v,hv⟩)
  exact Prod.ext es er

def old : Piece G q where
  useAt x := a.clear x ∧ Z.opens a i j x
  rep x := a.rep x (Z.site a i j x)
  sr := a.clear_r.prop ((Z.local_data a i j).comp Prod.fst) And
  rr := by
    have h : Reads G Name.see (Z.site a i j) := (Z.local_data a i j).comp Prod.snd
    letI : Finite (Set.range (Z.site a i j)) := h.finite_range
    have h' := reads_pi (u := fun x (v : Set.range (Z.site a i j)) => a.rep x v.val)
      (fun v => a.rep_r _)
    apply reads_lift (h.pair h')
    intro x y e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have he : a.rep x (Z.site a i j x) = a.rep y (Z.site a i j x) :=
      congrFun e₂ ⟨_,x,rfl⟩
    exact he.trans (congrArg (a.rep y) e₁)

theorem old_mem (x : Name G q) (hx : (Z.old a i j).useAt x) :
    (Z.old a i j).rep x ∈ V * (R i).image W.σ :=
  Finset.mul_mem_mul (a.rule.mem _) (Finset.mem_image_of_mem _ (Z.a.mem _ _ _ hx.2))

theorem old_ok [Countable J] {K : Subgroup G} (hK : K.map ρ ∈ M)
    (hr : Returns ρ L n Z.C K) {x : Name G q} (hz : Valid K T x)
    {g : G} (hg : g ∈ F ∧ Span ρ.ker L n g) (hk : ρ g ∈ P i)
    (hx : (Z.old a i j).useAt x) (hy : (Z.old a i j).useAt (g • x)) :
    x ((Z.old a i j).rep x) = x ((Z.old a i j).rep (g • x)*g) := by
  obtain ⟨z,hz',he⟩ := a.realizes Z.symm hx.1 hz hr Z.sub' Z.near
  let v := Z.site a i j x
  let w := Z.site a i j (g • x)
  have hv : v ∈ R i := Z.a.mem i j _ hx.2
  have hw : w ∈ R i := Z.a.mem i j _ hy.2
  have hv' := Z.sub (Z.mem i hv)
  have hw' := Z.sub (Z.mem i hw)
  have ht := Z.moves i w (Z.mem i hw) _ hk
  have e := Z.query i j z (a.reduced x) (fun v h => he v (Z.sub h))
  have e' := Z.query i j (ρ g • z) (a.reduced (g • x)) (by
    intro u hu
    have hu' := Z.moves i u hu _ hk
    exact (he _ hu').trans
      (a.shifted hx.1 hy.1 hg (Z.sub' (Z.sub hu)) (Z.sub' hu')).2)
  have hvw : z v = z (w*ρ g) := by
    have ho := Z.a.ok i j _ hK z hz' (ρ g)
      (e.1.mpr hx.2) (e'.1.mpr hy.2) hk
    rwa [e.2,e'.2] at ho
  have eq : v⁻¹*(w*ρ g) ∈ K.map ρ := by
    have hi := Z.ratios i v hv w hw _ hk
    have hs := hz'.detect hi v (by simpa [mul_assoc] using hvw)
    simpa [mul_assoc] using hs
  have h₁ := (a.same hx.1 hz hr (Z.sub' ht) (Z.sub' hv') eq).1
  have h₂ := (a.shifted hx.1 hy.1 hg (Z.sub' hw') (Z.sub' ht)).1
  exact a.letter (h₁.symm.trans h₂)

end Focus

end SolvableHyperfinite.Charts
