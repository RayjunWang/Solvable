import SolvableProof.GridWall

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord LocalHirschHyperfinite Alphabet Filter
open scoped Classical Pointwise IsMulCommutative

section
variable {D X I : Type*} [CommGroup D] [Countable D] [MulAction D X]
  {B : Alphabet D} {A : X → Prop} {k p : ℕ} {ψ : D →* MCoord I}

theorem coord_eq {P : Subgroup D} {d e : D}
    (hk : ∀ a ∈ P, ψ a = 1) (he : proj P d = proj P e) :
    ψ d = ψ e := by
  have hh : d / e ∈ P := (QuotientGroup.eq_one_iff _).mp (by
    change proj P _ = _
    rw [map_div,he,div_eq_one])
  exact div_eq_one.mp ((map_div ψ d e).symm.trans (hk _ hh))

/-- Propagate a cube along a path of quotient points. At each step we
replace its displacement by a short representative before continuing. -/
theorem trapped {P : Subgroup D} {x : X} {w c : Coord I} {C : ℕ}
    {u v : D ⧸ P} {Y : Set (D ⧸ P)}
    (hψ : ∀ a ∈ P, ψ a = 1)
    (hc : InCube p 0 c w)
    (hshort : ∀ g, B.W (C+1) g → ∀ d, Route B A (k+1) (g • x) d →
      ∃ e, Route B A k (g • x) e ∧ proj P e = proj P d)
    (hwall : ∀ g, B.W (C+1) g → proj P g * u ∈ Y →
      ¬ Wall B A k p ψ c ((ψ g).toAdd + w) (g • x))
    (hbound : ∀ g, Plus B A k p ψ c ((ψ g).toAdd + w) (g • x) →
      ∃ e, B.W C e ∧ proj P e = proj P g)
    (hflat : ∀ g e, B.W (C+1) g → B.W C e → proj P e = proj P g →
      ∀ w', Plus B A k p ψ c w' (g • x) → Plus B A k p ψ c w' (e • x))
    (h : (B.meter P).comp 1 Y u v) : (B.meter P).near C u v := by
  suffices ∃ g, B.W C g ∧ proj P g * u = v ∧
      Plus B A k p ψ c ((ψ g).toAdd + w) (g • x) by
    obtain ⟨g,hg,he,_⟩ := this
    exact B.near_iff.mpr ⟨g,hg,he⟩
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact ⟨1,word_one _ _,by simp,Or.inl (by simpa using hc)⟩
  | @tail a b _ edge ih =>
    obtain ⟨g,hg,rfl,hp⟩ := ih
    obtain ⟨t,ht,rfl⟩ := B.near_iff.mp edge.2.2
    have hw : B.W (C+1) (t*g) := B.mono (by omega) (word_mul ht hg)
    have hp' : Plus B A k p ψ c ((ψ t⁻¹).toAdd + ((ψ (t*g)).toAdd + w))
        (t⁻¹ • (t*g) • x) := by
      rw [← mul_smul,inv_mul_cancel_left,← add_assoc,← mcoord_mul,inv_mul_cancel_left]
      exact hp
    have hy : proj P (t*g) * u ∈ Y := by rw [map_mul,mul_assoc]; exact edge.2.1
    have hnew : Plus B A k p ψ c ((ψ (t*g)).toAdd + w) ((t*g) • x) := by
      by_cases hm : A ((t*g) • x)
      · exact plus_back hm (B.inverse ht) hp' (hshort _ hw) hψ
      by_contra hn
      exact hwall _ hw hy ⟨hm,hn,t⁻¹,B.inverse ht,hp'⟩
    obtain ⟨e,he,heq⟩ := hbound _ hnew
    refine ⟨e,he,by rw [heq,map_mul,mul_assoc],?_⟩
    rw [coord_eq hψ heq]
    exact hflat _ _ hw he heq _ hnew

end

variable {G X I : Type*} [Group G] [Countable G] [MulAction G X]
  {D : Subgroup G} [IsMulCommutative D]
  {B : Alphabet D} {A : X → Prop} {k p : ℕ} {ψ : D →* MCoord I}

/-- A centered cube is a trap for residual components in a word window. -/
theorem trap_window {P : Subgroup D} {x : X} {w c : Coord I}
    {b C R L : ℕ} {a : D} {Y : X → Prop}
    (ha : B.W R a) (hL : R+C+1+(k+1) ≤ L)
    (hψ : ∀ a ∈ P, ψ a = 1) (hc : InCube p 0 c w)
    (hf : B.Flat P L x A)
    (hf' : B.Flat P L x (fun y => fun i z => Plus B A k p ψ i z y))
    (hy : B.Flat P L x Y)
    (hb : (B.meter P).boundComp (B.window P L x A) 1 b) (hk : B.count b ≤ k)
    (hwall : ∀ g, B.W (C+1) g → Y (g • a • x) →
      ¬ Wall B A k p ψ c ((ψ g).toAdd + w) (g • a • x))
    (hbound : ∀ g, Plus B A k p ψ c ((ψ g).toAdd + w) (g • a • x) →
      ∃ e, B.W C e ∧ proj P e = proj P g)
    {v : D ⧸ P} (h : (B.meter P).comp 1 (B.window P R x Y) (proj P a) v) :
    (B.meter P).near C (proj P a) v := by
  apply trapped hψ hc _ _ hbound _ h
  · intro g hg d hd
    rw [← mul_smul] at hd ⊢
    exact window_shorten hd (word_mul hg ha) (by omega) le_rfl (by omega) hf hb hk
  · intro g hg hY
    apply hwall g hg
    rw [← mul_smul]
    exact hy.test (by omega) (B.mono (by omega) (word_mul hg ha)) (map_mul _ _ _) hY
  · intro g e hg he heq z
    rw [← mul_smul,← mul_smul]
    have htt := hf' (g*a) (e*a) (B.mono (by omega) (word_mul hg ha))
      (B.mono (by omega) (word_mul he ha)) (by rw [map_mul,map_mul,heq])
    exact (congrFun (congrFun htt c) z).mp

end SolvableHyperfinite.Grid
