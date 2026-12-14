import SolvableProof.GridTests
import MetabelianProof.CoreLength

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G : Type u} {X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


open PaletteBox PaletteScale Packing

/-- The large return test associated with a packing tie, written at the
tested point itself rather than at its center. -/
def Packed (C : Alphabet H) (S F : Finset G) (N p : ℕ)
    (X Y : Type*) [MulAction G X] : Prop :=
  ∀ (f : X → Y) (U : Finset G), ∃ q : X → Fin p, Reads G f q ∧
    ∀ z i (a b : H), C.W (3*N) a → C.W (3*N) b →
      q z = q (b.val • shift (S := S) i • a.val • z) →
        i ∈ tests f S F U (a.val • z)

theorem prepared_pack {A : Subgroup G} [A.Normal] [IsMulCommutative A]
    (hHA : H ≤ A) (C : Alphabet H) (S : Finset G) :
    ∃ p, ∀ N, ∃ F : Finset G, (∀ e ∈ F, e ∈ A) ∧
      ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y], Packed C S F N p X Y := by
  let L := ProperIntegerLength.ofCountable G
  let T := S*S⁻¹
  have hi (s : G) (hs : s ∈ T) : s⁻¹ ∈ T := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hs
    rw [mul_inv_rev]
    obtain ⟨z,hz,rfl⟩ := Finset.mem_inv.mp hb
    rw [inv_inv]
    exact Finset.mul_mem_mul hz (Finset.mem_inv.mpr ⟨_,ha,rfl⟩)
  obtain ⟨K,_,hK⟩ := generators_card A L
  let R := C.letters.sup (fun g => L.len g.val)
  let step := 1+2*T.sup L.len
  have hstep : 1 ≤ step := by unfold step; omega
  have hlen (s : G) (hs : s ∈ T) : 2*L.len s ≤ step := by
    have h := Nat.mul_le_mul_left 2 (Finset.le_sup (f := L.len) hs)
    unfold step
    omega
  refine ⟨palette K step T.card R,fun N => ?_⟩
  have hm : HasColor A L T R (3*N) (palette K step T.card R) :=
    hasColor_bounded A L T hi K step hstep hlen hK R _
  obtain ⟨E,hE,hQ⟩ := hm
  let B := (C.F (3*N)).image H.subtype
  have hb (b : H) (h : C.W (3*N) b) : b.val⁻¹ ∈ B :=
    Finset.mem_image_of_mem H.subtype (C.mem.mpr (C.inverse h))
  have hB (g : G) (hg : g ∈ B) : g ∈ A := by
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hg
    exact hHA d.property
  have hA (d : H) (hd : C.W (3*N) d) : d.val ∈ ambient A L R (3*N) := by
    apply word_into_ambient
    exact word_map H.subtype (fun g hg => (mem_generators A L R g.val).mpr
      ⟨hHA g.property, Finset.le_sup (f := fun u => L.len u.val) hg⟩) hd
  refine ⟨B*E*B,?_,?_⟩
  · intro e he
    obtain ⟨v,hv,b,hb,rfl⟩ := Finset.mem_mul.mp he
    obtain ⟨a,ha,w,hw,rfl⟩ := Finset.mem_mul.mp hv
    exact A.mul_mem (A.mul_mem (hB _ ha) (hE _ hw)) (hB _ hb)
  intro X _ Y _ f U
  obtain ⟨q,hq,hqq⟩ := hQ X Y f (U*B)
  refine ⟨q,hq,?_⟩
  intro z i a b ha hb' he
  have hs : shift i ∈ T := Finset.mul_mem_mul i.2.property
    (Finset.mem_inv.mpr ⟨_,i.1.property,rfl⟩)
  have hmv := (moves_mem A L T).mpr ⟨a.val,b.val,_,hA _ ha,hA _ hb',hs,rfl⟩
  obtain ⟨e,he',hw⟩ := hqq z _ hmv (by simpa only [mul_smul] using he)
  refine test_iff.mpr ⟨b.val⁻¹*e*a.val⁻¹,Finset.mul_mem_mul
    (Finset.mul_mem_mul (hb b hb') he') (hb a ha),fun w h => ?_⟩
  simpa only [mul_smul,inv_smul_smul] using
    hw (w*b.val⁻¹) (Finset.mul_mem_mul h (hb b hb'))

end SolvableHyperfinite.Grid
