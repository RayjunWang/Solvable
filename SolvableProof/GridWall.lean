import MetabelianProof.CutCubes
import SolvableProof.GridWindow

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet
open scoped Classical Pointwise IsMulCommutative

abbrev Coord (I : Type*) := I → ℤ
abbrev MCoord (I : Type*) := Multiplicative (I → ℤ)

variable {D X I : Type*} [CommGroup D] [MulAction D X]
  (B : Alphabet D) (A : X → Prop) (k p : ℕ) (ψ : D →* MCoord I)

/-- At a fixed displaced point, the chart can be expressed by its coordinate
and the homomorphism on horizontal steps. -/
def Plus (c w : Coord I) (x : X) : Prop :=
  InCube p 0 c w ∨ ∃ d, Route B A k x d ∧
    ∃ b, B.W 1 b ∧ InCube p 0 c ((ψ (b*d)).toAdd + w)

def Wall (c w : Coord I) (x : X) : Prop :=
  ¬ A x ∧ ¬ Plus B A k p ψ c w x ∧
    ∃ d, B.W 1 d ∧ Plus B A k p ψ c ((ψ d).toAdd + w) (d • x)

theorem mcoord_mul {H : Type*} [Group H] (φ : H →* MCoord I) (a b : H) :
    (φ (a*b)).toAdd = (φ a).toAdd + (φ b).toAdd := by rw [map_mul]; rfl

theorem mcoord_inv {H : Type*} [Group H] (φ : H →* MCoord I) (a : H) :
    (φ a⁻¹).toAdd = -(φ a).toAdd := by rw [map_inv]; rfl

variable {B A k p ψ} {c w : Coord I} {x : X} [Countable D]

theorem Plus.near (h : Plus B A k p ψ c w x) :
    ∃ d, B.W (k+1) d ∧ InCube p 0 c ((ψ d).toAdd + w) := by
  rcases h with h|⟨d,hd,b,hb,hc⟩
  · exact ⟨1,word_one _ _,by simpa using h⟩
  · exact ⟨b*d,B.mono (by omega) (word_mul hb hd.word),hc⟩

theorem Wall.near (h : Wall B A k p ψ c w x) :
    ∃ d, B.W (k+2) d ∧ InCube p 0 c ((ψ d).toAdd + w) := by
  obtain ⟨b,hb,hp⟩ := h.2.2
  obtain ⟨d,hd,hc⟩ := hp.near
  exact ⟨d*b,B.mono (by omega : (k+1)+1 ≤ k+2) (word_mul hd hb),by rwa [mcoord_mul,add_assoc]⟩

theorem cube_extend {e : ℕ}
    (h : ∃ d, B.W (k+2) d ∧ InCube p 0 c ((ψ d).toAdd + w))
    (he : ∀ d, B.W (k+2) d → ∀ i, |(ψ d).toAdd i| ≤ (e : ℤ)) :
    InCube p e c w := by
  obtain ⟨d,hd,hc⟩ := h
  rw [← Nat.zero_add e]
  apply inCube_enlarge hc
  intro i
  simpa only [Pi.add_apply,add_sub_cancel_right] using he _ hd i

/-- A first exit through the forbidden set can be shortened backwards. -/
theorem plus_back {d : D} {P : Subgroup D}
    (ha : A x) (hd : B.W 1 d)
    (h : Plus B A k p ψ c ((ψ d).toAdd + w) (d • x))
    (hshort : ∀ a, Route B A (k+1) x a → ∃ e, Route B A k x e ∧ proj P e = proj P a)
    (hψ : ∀ a ∈ P, ψ a = 1) :
    Plus B A k p ψ c w x := by
  right
  rcases h with hu|⟨a,hrt,v,hv,hc⟩
  · exact ⟨1,Route.refl ha,d,hd,by simpa using hu⟩
  obtain ⟨e,he,heq⟩ := hshort _ (Route.extend ha hd hrt)
  have hker : e / (a*d) ∈ P := (QuotientGroup.eq_one_iff _).mp (by
    change proj P _ = _
    rw [map_div,heq,div_eq_one])
  have he' := hψ _ hker
  rw [map_div,div_eq_one] at he'
  refine ⟨e,he,v,hv,?_⟩
  rw [map_mul,he',← map_mul,← mul_assoc,mcoord_mul ψ (v*a) d,add_assoc]
  exact hc

section Local
variable {G Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D' : Subgroup G} [IsMulCommutative D'] (B' : Alphabet D')
  {f : X → Y} (k p : ℕ) (ψ' : D' →* MCoord I)

theorem reads_plus (ha : Reads G f A) :
    Reads G f (fun x => fun c w => Plus B' A k p ψ' c w x) := by
  refine reads_lift (reads_route B' ha k) ?_
  intro x y he
  simp only [Plus,he]

theorem reads_wall (ha : Reads G f A) :
    Reads G f (fun x => fun c w => Wall B' A k p ψ' c w x) := by
  have h := reads_plus B' k p ψ' ha
  have hm := reads_pi (u := fun x (d : B'.F 1) => fun c w => Plus B' A k p ψ' c w (d.val • x))
    (fun d => h.move d.val.val)
  refine reads_lift ((ha.pair h).pair hm) ?_
  intro x y he
  obtain ⟨he',ht⟩ := Prod.mk.inj he
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he'
  funext c w
  have eq := congrFun (congrFun he₂ c) w
  change Plus B' A k p ψ' c w x = Plus B' A k p ψ' c w y at eq
  have em (d : D') (hd : B'.W 1 d) :
      Plus B' A k p ψ' c ((ψ' d).toAdd + w) (d • x) =
      Plus B' A k p ψ' c ((ψ' d).toAdd + w) (d • y) :=
    congrFun (congrFun (congrFun ht ⟨d,B'.mem.mpr hd⟩) c) _
  simp only [Wall,he₁,eq]
  exact propext (and_congr_right (fun _ => and_congr_right (fun _ =>
    exists_congr (fun d => and_congr_right (fun hd => iff_of_eq (em d hd))))))

end Local
end SolvableHyperfinite.Grid
