import SolvableProof.Boards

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

namespace Layout

variable (W : Layout ρ L B C n)

def across (S : Finset G) := W.liftSites * S * W.liftSites⁻¹

theorem in_across {v w : J} {g : G} {S : Finset G}
    (hv : v ∈ W.U) (hw : w ∈ W.U) (hg : g ∈ S) :
    W.σ v * g * (W.σ w)⁻¹ ∈ W.across S :=
  Finset.mul_mem_mul (Finset.mul_mem_mul (Finset.mem_image_of_mem _ hv) hg)
    (Finset.inv_mem_inv (Finset.mem_image_of_mem _ hw))

def horiz (F : Finset G) :=
  (W.across (F ∪ (L.finite_ball n).toFinset)).filter (· ∈ W.D)

theorem in_horiz {v w : J} {g : G} {F : Finset G}
    (hv : v ∈ W.U) (hw : w ∈ W.U) (hk : v * ρ g = w)
    (hg : g ∈ F ∧ Span ρ.ker L n g ∨ L.len g ≤ n) :
    W.σ v * g * (W.σ w)⁻¹ ∈ W.horiz F := by
  apply Finset.mem_filter.mpr
  constructor
  · apply W.in_across hv hw
    rcases hg with h|h
    · exact Finset.mem_union_left _ h.1
    · exact Finset.mem_union_right _ ((L.finite_ball n).mem_toFinset.mpr h)
  · exact W.step (hg.elim (·.2) Span.short) hv hw hk

def scan (χ : Name G q → Fin W.p) (z : Name G q) := (χ z, Name.see z)

end Layout

structure Station (W : Layout ρ L B C n) (F S V Y T : Finset G) (q : ℕ) where
  χ : Name G q → Fin W.p
  reads : Reads G Name.see χ
  det : W.Detect V T χ
  rule : Grid.Rule (W.scan χ) (W.horiz F) (W.across S) V Y (Grid.size W.D)

variable {W : Layout ρ L B C n} {F S V Y T : Finset G}

theorem station (W : Layout ρ L B C n) (F S : Finset G) :
    ∃ V Y T : Finset G, (∀ a ∈ V, a ∈ W.D) ∧ 1 ∈ T ∧ (∀ s ∈ T, s⁻¹ ∈ T) ∧
      ∀ q, Nonempty (Station W F S V Y T q) := by
  obtain ⟨V,Y,hV,_,h⟩ := Grid.grid (D := W.D) (A := ρ.ker) band_le (band_fg _ _ _)
    (W.horiz F) (W.across S) (fun g hg => (Finset.mem_filter.mp hg).2)
  obtain ⟨T,hi,h1,hd⟩ := W.detection hV
  refine ⟨V,Y,T,hV,h1,hi,fun q => ?_⟩
  obtain ⟨χ,hr,ht⟩ := hd q
  obtain ⟨r⟩ := h (Name G q) (Fin W.p × Fin q) (W.scan χ)
  exact ⟨χ,hr,ht,r⟩

namespace Station

variable (A₀ : Station W F S V Y T q)

def use (z : Name G q) (w : J) (i : Fin (Grid.size W.D)) :=
  (A₀.rule.extra i).supp (W.σ w • z)

def clear (z : Name G q) :=
  ∀ w ∈ W.U, ∀ i, ¬ A₀.use z w i

def rep (z : Name G q) (w : J) := A₀.rule.rep (W.σ w • z) * W.σ w

def obs (z : Name G q) (w : J) := W.scan A₀.χ (A₀.rep z w • z)

def raw (z : Name G q) (w : J) := (A₀.obs z w).1

def reduced (z : Name G q) : Name J (B.card+1) :=
  ⟨layerNormalize B (A₀.raw z)⟩

theorem scans : Reads G Name.see (W.scan A₀.χ) := A₀.reads.pair (reads_id _ _)

theorem clear_r : Reads G Name.see A₀.clear := by
  let t := fun z (w : W.U) (i : Fin (Grid.size W.D)) => A₀.use z w.val i
  have h : Reads G Name.see t :=
    reads_pi (fun w => reads_pi (fun i => A₀.scans.trans
      ((A₀.rule.extra i).sr.move (W.σ w.val))))
  apply reads_lift h
  intro x y e
  have ee (w) (hw : w ∈ W.U) (i) : A₀.use x w i = A₀.use y w i :=
    congrFun (congrFun e ⟨w,hw⟩) i
  exact propext ⟨fun h w hw i => (ee w hw i).symm ▸ h w hw i,
    fun h w hw i => (ee w hw i) ▸ h w hw i⟩

theorem rep_r (w : J) : Reads G Name.see (fun z => A₀.rep z w) :=
  (A₀.scans.trans (A₀.rule.rr.move (W.σ w))).comp (· * W.σ w)

theorem raw_r (w : J) : Reads G Name.see (fun z => A₀.raw z w) := by
  let b (z : Name G q) : V := ⟨A₀.rule.rep (W.σ w • z), A₀.rule.mem _⟩
  have h : Reads G Name.see b := reads_lift (A₀.scans.trans (A₀.rule.rr.move (W.σ w)))
    (fun _ _ e => Subtype.ext e)
  exact reads_shift (g := fun a : V => a.val * W.σ w) h A₀.reads

theorem reduced_r (w : J) : Reads G Name.see (fun z => A₀.reduced z w) := by
  let E := ball B (localRadius B.card W.p)
  have h := reads_pi (u := fun z (a : E) => A₀.raw z (a.val*w)) (fun a => A₀.raw_r _)
  exact reads_lift h (fun x y e => layerNormalize_agree B (A₀.raw x) (A₀.raw y) w w
    (fun a ha => congrFun e ⟨a,ha⟩))

end Station

end SolvableHyperfinite.Charts
