import SolvableProof.GridShadow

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


variable {F : Finset G} {R M t' : ℕ} {h : Finset G}

/-- A barrier applies to any further local thinning of the remaining domain.
This makes the guarantee persist under all later cuts. -/
def Barrier (B : Alphabet D) (t t' : ℕ) (h : Finset G) (R M : ℕ)
    (p : Paint D f S F) (eligible marked : X → Prop) :=
  ∀ Y : X → Prop, Reads G f Y → (∀ x, Y x → clear p x) →
  ∀ᶠ W : Finset G in atTop, ∀ x, Good B f t t' h W x →
    ∀ a, B.W R a → marked (a • x) →
    (∀ g, B.W (M+1) g → Y (g • a • x) → eligible (g • a • x)) →
    ∀ v, (B.meter (B.K f t W x)).comp 1 (B.window (B.K f t W x) R x Y)
      (proj _ a) v → (B.meter (B.K f t W x)).near M (proj _ a) v

namespace Barrier
variable {p q : Paint D f S F} {z z' : X → Prop}

theorem mono {M' : ℕ} (hz : Barrier B t t' h R M p eligible z)
    (hM : M ≤ M') (hp : Extends p q) : Barrier B t t' h R M' q eligible z := by
  intro Y hY hy
  filter_upwards [hz Y hY (fun x hx => hp.clear x (hy x hx))] with W hW x hg a ha hm he v hv
  exact (B.meter _).mono hM
    (hW x hg a ha hm (fun g hw => he g (B.mono (by omega) hw)) v hv)

theorem union (hz : Barrier B t t' h R M p eligible z)
    (hz' : Barrier B t t' h R M p eligible z') :
    Barrier B t t' h R M p eligible (fun x => z x ∨ z' x) := by
  intro Y hY hy
  filter_upwards [hz Y hY hy,hz' Y hY hy] with W hv hw x hg a ha hm
  exact hm.elim (hv x hg a ha) (hw x hg a ha)

theorem cover {U : X → Prop} (hz : Barrier B t t' h R M p eligible z)
    (hU : ∀ x, U x → z x) : Barrier B t t' h R M p eligible U := by
  intro Y hY hy
  filter_upwards [hz Y hY hy] with W hv x hg a ha hm
  exact hv x hg a ha (hU _ hm)

end Barrier

namespace View

variable (V : View E K N f eligible) (L : Lens E K t b)
  {p q : Paint D f S F}

def Adds (p q : Paint D f S F) :=
  ∀ β x, (q β).supp x ↔ (p β).supp x ∨ V.present L (p β).shadow β x

theorem adds (hi : ∀ s ∈ S, s⁻¹ ∈ S) (hF : ∀ a, C.W (2*N) a → a.val ∈ F)
    (p : Paint D f S F) : ∃ q, V.Adds L p q := by
  choose w hw using fun β => V.patch L _ hF (p β).shadow_r β
  refine ⟨fun β => (p β).add (w β) E.one hi (fun x hx =>
    V.avoid L _ ((hw β x).mp hx)),?_⟩
  exact fun β x => or_congr Iff.rfl (hw β x)

theorem safe (hn : L.need ≤ N) (hc : V.Valid t t' h (2*R)) (ha : V.Adds L p q)
    (hp : Safe p B t t' h (2*R) b) :
    Safe q B t t' h (2*R) L.next := by
  haveI : Nonempty ↥S := ⟨E.base⟩
  have copies' := eventually_all.mpr (fun β =>
    V.copies L (p β).shadow β (2*R) (p β).shadow_r)
  filter_upwards [hp,hc,copies'] with W hw hw' hh x hg β
  let P := B.K f t W x
  let M := B.meter P
  let A := (p β).shadow
  let new := fun y : X => ∃ s : S, V.present L A β (s.val • y)
  have hu : B.window P (2*R) x (q β).shadow ⊆
      B.window P (2*R) x A ∪ B.window P (2*R) x new := by
    rintro u ⟨d,hd,e,s,hs⟩
    rcases (ha β _).mp hs with h|h
    · exact Or.inl ⟨d,hd,e,s,h⟩
    · exact Or.inr ⟨d,hd,e,s,h⟩
  have hlen : 2 * (Fintype.card ↥S * (L.bound + (1+b+1)) + (1+b+1)) ≤ N := by
    rw [Fintype.card_coe]
    unfold Lens.need Lens.next at hn
    omega
  have hf := hh β x
  have hnew : M.boundComp (B.window P (2*R) x new) (1+b+1) (S.card*(L.bound+(1+b+1))) := by
    rw [← Fintype.card_coe S]
    refine bound_tagged M (V.tag L A β P (2*R) x) ?_ hlen ?_ ?_
    · rintro u ⟨d,hd,he,s,a,c,hac⟩
      exact ⟨⟨_,c⟩,s,d,hd,he,a,hac,rfl⟩
    · intro u v i j s s' hu hv hd
      exact tag_eq hf hu hv (by omega) hd
    · intro u v i s hu hv hd
      exact tag_close hf hu hv (B.k_mem f t W x) (hw' x hg s) hd
  exact M.boundComp_mono hu le_rfl le_rfl (M.boundComp_union_of_added (hw x hg β) hnew)

theorem barrier (hn : L.need ≤ N) (hR : N ≤ R) (hc : V.Valid t t' h (2*R))
    (ha : V.Adds L p q) (hp : Safe p B t t' h (2*R) b) :
    Barrier B t t' h R L.bound q eligible V.centered := by
  intro Y hY hy
  have hflat := eventually_all.mpr (fun β =>
    B.flat ((p β).shadow_r.pair (reads_plus B (B.count b) L.side (L.ψ E.base)
      (p β).shadow_r)) t (2*R))
  filter_upwards [hp,hc,hflat,B.flat hY t (2*R)] with W hw hw' hh hfy x hg a ha' hz he v hv
  obtain ⟨u,hu,z,hz,huz⟩ := hz
  let P := B.K f t W x
  let c := cubeOf L.side (L.φ u).toAdd
  let β := parity c
  have hcomp := hw' x hg E.base a (B.mono (by omega) ha') u (C.mono (by omega) hu)
    z hz (by simpa using huz)
  have hkill (d : D) (hd : d ∈ P) : L.ψ E.base d = 1 := L.kill _ (hcomp.1 hd)
  have hwidth := L.width
  have hcube : InCube L.side 0 c (L.φ u).toAdd := inCube_cubeOf (by omega) _
  have hr : R + L.bound + 1 + (B.count b + 1) ≤ 2*R := by unfold Lens.need at hn; omega
  refine trap_window (A := (p β).shadow) (k := B.count b) ha' hr hkill hcube
    (fun d e hd he h => (Prod.mk.inj (hh β x d e hd he h)).1)
    (fun d e hd he h => (Prod.mk.inj (hh β x d e hd he h)).2)
    (hfy x) (hw x hg β) le_rfl ?_ (L.plus_bound (B.k_mem _ _ _ _) hcomp hcube) hv
  intro g hg' hY' hwall
  let w := E.e E.base g * u
  have hnear : C.W (2*N) w := C.mono (by unfold Lens.need at hn; omega)
    (word_mul (E.word E.base hg') hu)
  have heq : w.val • z = g • a • x := by
    simp only [w,Subgroup.coe_mul,mul_smul,huz,Bridge.base_act]
  have hz' : V.Z (w.val⁻¹ • g • a • x) := by rw [← heq,inv_smul_smul]; exact hz
  apply hy _ hY' β
  apply (ha β _).mpr
  right
  refine ⟨w,c,hnear,hz',he g hg' hY',rfl,?_⟩
  unfold w
  rw [mcoord_mul]
  exact hwall

end View
end SolvableHyperfinite.Grid
