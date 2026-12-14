import SolvableProof.GridView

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


open Set

theorem bound_tagged {Q I J : Type*} [MeasurableSpace Q] [Fintype J] [Nonempty J]
    (D : BorelNear Q) {A : Set Q} (tag : I → J → Q → Prop)
    (covered : ∀ x ∈ A, ∃ i j, tag i j x)
    {R N B : ℕ}
    (hN : 2 * (Fintype.card J * (B + R) + R) ≤ N)
    (hSep : ∀ ⦃x y i i' j j'⦄,
      tag i j x → tag i' j' y → D.near R x y → i = i')
    (hLocal : ∀ ⦃x y i j⦄,
      tag i j x → tag i j y → D.near N x y → D.near B x y) :
    D.boundComp A R (Fintype.card J * (B + R)) := by
  have hExists (x : A) : ∃ ij : I × J, tag ij.1 ij.2 (x : Q) := by
    obtain ⟨i,j,hij⟩ := covered _ x.property
    exact ⟨(i,j),hij⟩
  let code (x : A) := (hExists x).choose
  have hCode (x : A) : tag (code x).1 (code x).2 (x : Q) := (hExists x).choose_spec
  let label (x : Q) : J := if hx : x ∈ A then (code ⟨x, hx⟩).2 else Classical.choice (inferInstance : Nonempty J)
  have hLabel (x : A) : label (x : Q) = (code x).2 := by
    simp only [label, dif_pos x.property, Subtype.coe_eta]
  intro x y hxy
  have hx := D.comp_start hxy
  let i := (code ⟨x, hx⟩).1
  let U : Set Q := {w | ∃ hw : w ∈ A, (code ⟨w, hw⟩).1 = i}
  have hSame : D.comp R U x y := by
    rcases hxy with ⟨_, hh⟩
    induction hh with
    | refl => exact D.comp_refl ⟨hx, rfl⟩
    | @tail a b _ e ih =>
        obtain ⟨ha, hei⟩ := D.comp_end ih
        have h := hSep (hCode ⟨a, ha⟩) (hCode ⟨b, e.2.1⟩) e.2.2
        exact D.comp_trans ih (D.comp_single (D.comp_end ih) ⟨e.2.1, h.symm.trans hei⟩ e.2.2)
  refine D.boundComp_of_local_label_diameters label hN ?_ hSame
  rintro a b ⟨ha, hea⟩ ⟨hb, heb⟩ heq hab
  have hLab : (code ⟨a, ha⟩).2 = (code ⟨b, hb⟩).2 :=
    (hLabel ⟨a, ha⟩).symm.trans (heq.trans (hLabel ⟨b, hb⟩))
  have hca : tag i (code ⟨a, ha⟩).2 a := by
    rw [← hea]
    exact hCode ⟨a, ha⟩
  have hcb : tag i (code ⟨a, ha⟩).2 b := by
    rw [hLab, ← heb]
    exact hCode ⟨b, hb⟩
  exact hLocal hca hcb hab


theorem diff_of_kill {I : Type*} (φ : H →* MCoord I) (hk : ∀ a ∈ K, φ a = 1)
    {a b v : H} (h : b⁻¹*v*a ∈ K) :
    (φ b).toAdd - (φ a).toAdd = (φ v).toAdd := by
  have hh := congrArg Multiplicative.toAdd (hk _ h)
  rw [mcoord_mul,mcoord_mul,mcoord_inv] at hh
  change -(φ b).toAdd + (φ v).toAdd + (φ a).toAdd = 0 at hh
  have he := (neg_add_eq_zero.mp (show -(φ b).toAdd + ((φ v).toAdd + (φ a).toAdd) = 0 by
    rw [← add_assoc]; exact hh))
  rw [sub_eq_iff_eq_add]
  exact he

namespace View
variable (V : View E K N f eligible) (L : Lens E K t b) (A : X → Prop)

def description (β : Parity D) (s : S) (a : H) (y : X) :=
  (V.code (a.val⁻¹ • s.val • y), V.occurrence L A β (s.val • y) a)

def tag (β : Parity D) (P : Subgroup D) (r : ℕ) (x : X)
    (i : ℕ × Coord (Axis D)) (s : S) (u : D ⧸ P) : Prop :=
  ∃ d, B.W r d ∧ proj P d = u ∧ ∃ a,
    V.occurrence L A β (s.val • d • x) a i.2 ∧
    V.code (a.val⁻¹ • s.val • d • x) = i.1

def Copies (β : Parity D) (P : Subgroup D) (r : ℕ) (x : X) :=
  ∀ s a, C.W (2*N) a → B.Flat P (r+N) x (V.description L A β s a)

theorem copies (β : Parity D) (r : ℕ) (hA : Reads G f A) :
    ∀ᶠ W : Finset G in atTop, ∀ x, V.Copies L A β (B.K f t W x) r x := by
  have hd : ∀ᶠ W : Finset G in atTop, ∀ s : S, ∀ a ∈ C.F (2*N), ∀ x,
      B.Flat (B.K f t W x) (r+N) x (V.description L A β s a) := by
    apply eventually_all.mpr
    intro s
    apply (eventually_all_finset _).mpr
    intro a _
    exact B.flat ((V.occurrence_r L A hA β a).move s.val) t _
  filter_upwards [hd] with W hW x s a ha
  exact hW s a (C.mem.mpr ha) x

variable {V L A} {β : Parity D} {P : Subgroup D} {r : ℕ} {x : X}
  {i j : ℕ × Coord (Axis D)} {s s' : S} {u v : D ⧸ P}

theorem replace_offset (hf : V.Copies L A β P r x) (ht : V.tag L A β P r x i s u)
    {e : D} (he : B.W (r+N) e) (heq : proj P e = u) :
    ∃ a, V.occurrence L A β (s.val • e • x) a i.2 ∧
      V.code (a.val⁻¹ • s.val • e • x) = i.1 := by
  obtain ⟨d,hd,hde,a,ha,hc⟩ := ht
  have h := hf s a ha.1 d e (B.mono (by omega) hd) he (hde.trans heq.symm)
  obtain ⟨hh,hh'⟩ := Prod.mk.inj h
  exact ⟨a,(congrFun hh' i.2).mp ha,hh.symm.trans hc⟩

theorem tag_eq (hf : V.Copies L A β P r x)
    (ht : V.tag L A β P r x i s u) (ht' : V.tag L A β P r x j s' v)
    (hn : 1+b+1 ≤ N) (huv : (B.meter P).near (1+b+1) u v) : i = j := by
  obtain ⟨d,hd,rfl,a,ha,hc⟩ := ht
  obtain ⟨w,hw,rfl⟩ := B.near_iff.mp huv
  obtain ⟨a',ha',hc'⟩ := replace_offset hf ht' (B.mono (by omega) (word_mul hw hd))
    (map_mul _ _ _)
  obtain ⟨he,v,hv,hk⟩ := V.cross (d • x) s s' ha.2.2.1 _ hn w hw a a'
    ha.1 ha'.1 _ _ ha.2.1 ha'.2.1 (smul_inv_smul _ _) (by rw [smul_inv_smul,mul_smul])
  refine Prod.ext (hc.symm.trans (he.trans hc')) ?_
  apply cube_eq_of_close_of_sameParity L.width (V.at_cube L A ha) (V.at_cube L A ha')
    (parity_eq (ha.2.2.2.1.trans ha'.2.2.2.1.symm))
  apply close_symm
  intro l
  change |((L.φ a').toAdd - (L.φ a).toAdd) l| ≤ _
  rw [diff_of_kill L.φ L.kill hk]
  exact L.medium v hv l

theorem tag_close (hf : V.Copies L A β P r x)
    (ht : V.tag L A β P r x i s u) (ht' : V.tag L A β P r x i s v)
    (hP : P ∈ B.possibilities t)
    (hco : ∀ d, B.W r d → ∀ a, C.W (2*N) a →
      ∀ z, V.Z z → a.val • z = s.val • d • x → Compatible E K P s)
    (huv : (B.meter P).near N u v) : (B.meter P).near L.bound u v := by
  obtain ⟨d,hd,rfl,a,ha,hc⟩ := ht
  obtain ⟨w,hw,rfl⟩ := B.near_iff.mp huv
  obtain ⟨a',ha',hc'⟩ := replace_offset hf ht' (B.mono (by omega) (word_mul hw hd))
    (map_mul _ _ _)
  have hk := V.same (d • x) s w hw a a' ha.1 ha'.1 _ _ ha.2.1 ha'.2.1
    (smul_inv_smul _ _) (by rw [smul_inv_smul,mul_smul]) (hc.trans hc'.symm)
  have he := diff_of_kill L.φ L.kill hk
  have hh := close_of_sameCube (V.at_cube L A ha') (V.at_cube L A ha)
  have hco' := hco d hd a ha.1 _ ha.2.1 (smul_inv_smul _ _)
  obtain ⟨u,hu,hue⟩ := L.back s P hP hco' w (fun k => by rw [← he]; exact hh k)
  exact B.near_iff.mpr ⟨u,hu,by rw [hue]⟩

end View
end SolvableHyperfinite.Grid
