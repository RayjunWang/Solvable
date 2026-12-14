import SolvableProof.Centers
import MetabelianProof.CutPacking

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace SolvableHyperfinite

open MetabelianHyperfinite LocalHirschHyperfinite

variable {G X Y Z : Type*} [Group G] [MulAction G X] {f : X → Y}

theorem Reads.of_subgroup {D : Subgroup G} {q : X → Z} (h : Reads D f q) :
    Reads G f q := by
  classical
  obtain ⟨V,hV⟩ := h
  exact ⟨V.image D.subtype,fun x y h => hV x y
    (fun g hg => h _ (Finset.mem_image_of_mem _ hg))⟩

/-- The image is recognizable from the translated decisions, without testing
equality of points. Distinct selected points may have identical names. -/
theorem local_net [Finite Z] (B : Finset G) (h₁ : 1 ∈ B) (hi : ∀ g ∈ B, g⁻¹ ∈ B)
    {q : X → Z} (hq : Reads G f q) :
    ∃ P : X → Prop, Reads G f P ∧ (∀ x, ∃ g ∈ B, P (g • x)) ∧
      ∀ x y, P x → P y → moveRel (B : Set G) x y → q x = q y := by
  classical
  letI := Fintype.ofFinite Z
  let e := Fintype.equivFin Z
  obtain ⟨v,hv,hc⟩ := select_centers B _ h₁ hi (hq.comp e)
  let P (x : X) := ∃ g : B, v (g.val⁻¹ • x) = g
  have hp (x : X) (h : P x) : ∃ y, (v y).val • y = x := by
    obtain ⟨g,hg⟩ := h
    exact ⟨g.val⁻¹ • x,by rw [hg,smul_inv_smul]⟩
  refine ⟨P,reads_ex (u := fun x (g : B) => v (g.val⁻¹ • x) = g)
    (fun g => (hv.move _).comp (· = g)),?_,?_⟩
  · intro x
    exact ⟨(v x).val,(v x).property,v x,by rw [inv_smul_smul]⟩
  · intro x y hx hy h
    obtain ⟨u,rfl⟩ := hp x hx
    obtain ⟨w,rfl⟩ := hp y hy
    exact e.injective (hc _ _ h)

private theorem pick_spec (U : Finset ℕ) : ∃ k, k ≤ U.card ∧ k ∉ U := by
  by_contra! he
  have h : Finset.range (U.card+1) ⊆ U :=
    fun k hk => he k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have h' := Finset.card_le_card h
  rw [Finset.card_range] at h'
  omega

section
open scoped Classical

variable (B : Finset G) (P : X → Prop) (k : X → ℕ)

private def used (n : ℕ) (v : X → ℕ) (x : X) :=
  (B.filter (fun g => P (g • x) ∧ k (g • x) < n)).image (fun g => v (g • x))

private def gc : ℕ → X → ℕ
  | 0 => fun _ => 0
  | n+1 => fun x => if k x = n then
    (pick_spec (used B P k n (gc n) x)).choose else gc n x

private theorem gc_stable (x : X) {n : ℕ} (h : k x < n) :
    gc B P k n x = gc B P k (k x+1) x := by
  refine Nat.le_induction rfl (fun n hn ih => ?_) n h
  rw [gc]
  exact (if_neg (by omega : k x ≠ n)).trans ih

private theorem gc_reads (hp : Reads G f P) (hk : Reads G f k) (n : ℕ) :
    Reads G f (gc B P k n) := by
  induction n with
  | zero => exact reads_const G _ 0
  | succ n ih =>
    have h := reads_pi (u := fun x (g : B) =>
      (P (g.val • x),k (g.val • x),gc B P k n (g.val • x)))
      (fun g => ((hp.pair (hk.pair ih)).move g.val))
    refine reads_lift ((hk.pair ih).pair h) ?_
    intro x y he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    obtain ⟨hx,hg⟩ := Prod.mk.inj ha
    have aux (g : G) (h : g ∈ B) := Prod.mk.inj (congrFun hb ⟨g,h⟩)
    have hu : used B P k n (gc B P k n) x = used B P k n (gc B P k n) y := by
      unfold used
      have eq : B.filter (fun g => P (g • x) ∧ k (g • x) < n) =
          B.filter (fun g => P (g • y) ∧ k (g • y) < n) := by
        apply Finset.filter_congr
        intro g h
        obtain ⟨h₁,h₂⟩ := aux g h
        exact and_congr (iff_of_eq h₁) (by simpa only [(show k (g • x) = k (g • y) from (Prod.mk.inj h₂).1)])
      rw [eq]
      apply Finset.image_congr
      intro g h
      exact (Prod.mk.inj (aux g (Finset.mem_filter.mp h).1).2).2
    simp only [gc,hx,hu,hg]

/-- Greedy coloring of an induced graph with a bound in terms of the number
of different colors already assigned at neighbors of a vertex. -/
theorem local_greedy (hi : ∀ g ∈ B, g⁻¹ ∈ B) (hp : Reads G f P)
    [Finite Z] {q : X → Z} (hq : Reads G f q) :
    ∃ v : X → ℕ, Reads G f v ∧
      (∀ x y, P x → P y → moveRel (B : Set G) x y → v x = v y → q x = q y) ∧
      ∀ x, v x ≤ (((B.image (fun g => g • x)).filter P).image v).card := by
  letI := Fintype.ofFinite Z
  let e := Fintype.equivFin Z
  let k (x : X) := (e (q x)).val
  let v (x : X) := gc B P k (k x+1) x
  have hs (x : X) : v x ≤ (used B P k (k x) v x).card ∧ v x ∉ used B P k (k x) v x := by
    have he : v x = (pick_spec (used B P k (k x) v x)).choose := by
      have hu : used B P k (k x) (gc B P k (k x)) x = used B P k (k x) v x := by
        unfold used
        apply Finset.image_congr
        intro g hg
        exact gc_stable B P k _ (Finset.mem_filter.mp hg).2.2
      change gc B P k (k x+1) x = _
      simp only [gc,ite_true,hu]
    exact he.symm ▸ (pick_spec _).choose_spec
  have low (x y : X) (hy : P y) (h : moveRel (B : Set G) x y) (hl : k y < k x) :
      v x ≠ v y := by
    obtain ⟨g,hg,rfl⟩ := h
    intro heq
    exact (hs x).2 (heq.symm ▸ Finset.mem_image_of_mem
      (fun g : G => v (g • x)) (Finset.mem_filter.mpr ⟨hg,hy,hl⟩))
  refine ⟨v,?_,?_,?_⟩
  · have ht := gc_reads B P k hp (hq.comp (fun z => (e z).val)) (Fintype.card Z)
    exact reads_lift ht (fun x y h => (gc_stable B P k x (e (q x)).isLt).symm.trans
      (h.trans (gc_stable B P k y (e (q y)).isLt)))
  · intro x y hx hy hm he
    apply e.injective
    apply Fin.ext
    change k x = k y
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · obtain ⟨g,hg,rfl⟩ := hm
      exact low (g • x) x hx ⟨g⁻¹,hi _ hg,inv_smul_smul g x⟩ h he.symm
    · exact low _ _ hy hm h he
  · intro x
    apply (hs x).1.trans
    apply Finset.card_le_card
    intro a ha
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hg,hp',_⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem (fun g : G => g • x) hg,hp'⟩)

end
end SolvableHyperfinite
