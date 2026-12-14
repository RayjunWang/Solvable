import SolvableProof.Local
import MetabelianProof.PaletteRadius

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

theorem greedy_ne (edge : Fin d → X → X) (hSym : Symmetric edge)
    {seed : X → ℕ} (i : Fin d) (x : X) (h : seed x ≠ seed (edge i x)) :
    greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
  have low (x : X) (i : Fin d) (hle : seed (edge i x) < seed x) :
      greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
    change greedyState edge seed (seed x+1) x ≠ greedyColor edge seed (edge i x)
    rw [greedyState,if_pos rfl, ← greedyState_stabilizes edge seed (edge i x) hle]
    exact freshColor_ne _ i
  rcases lt_or_gt_of_ne h with hl|hl
  · obtain ⟨j,hj⟩ := hSym i x (fun e => h (congrArg seed e.symm))
    have hh := low (edge i x) j (by rw [hj]; exact hl)
    rw [hj] at hh
    exact hh.symm
  · exact low x i hl

theorem bit_ne (edge : Fin d → X → X) {q : X → Fin p}
    (i : Fin d) (x : X) (h : q x ≠ q (edge i x)) :
    bitCompress edge q x ≠ bitCompress edge q (edge i x) := by
  intro he
  have hi := congrFun ((tupleCode d p).injective he) i
  have hk : bitPosition (q x) (q (edge i x)) =
      bitPosition (q (edge i x)) (q (edge i (edge i x))) := congrArg Prod.fst hi
  have hv : (q x).val.testBit (bitPosition (q x) (q (edge i x))).val =
      (q (edge i x)).val.testBit (bitPosition (q (edge i x)) (q (edge i (edge i x)))).val :=
    congrArg Prod.snd hi
  rw [← hk] at hv
  exact bitPosition_works h hv

theorem layer_ne (B : Finset J) (hb : ∀ b ∈ B, b⁻¹ ∈ B)
    {q : J → Fin p} {s v} (hs : s ∈ B) (h : q v ≠ q (s*v)) :
    layerNormalize B q v ≠ layerNormalize B q (s*v) := by
  let i := (layerEnum B).symm ⟨s,hs⟩
  have hi : layerEdge B i v = s*v := by simp [layerEdge,i]
  rw [← hi] at h ⊢
  unfold layerNormalize fourRoundColor compress
  apply greedy_ne _ (layerEdge_symmetric B hb) i v
  exact fun e => bit_ne _ i v (bit_ne _ i v (bit_ne _ i v (bit_ne _ i v h))) (Fin.ext e)

/-- Right-translation names and their central observation. -/
structure Name (J : Type u) (p : ℕ) where
  atSite : J → Fin p

namespace Name

instance : CoeFun (Name J p) (fun _ => J → Fin p) := ⟨atSite⟩

@[ext] theorem ext {z w : Name J p} (h : ∀ i, z i = w i) : z = w := by
  cases z; cases w
  exact congrArg Name.mk (funext h)

instance : MulAction J (Name J p) where
  smul g z := ⟨fun i => z (i*g)⟩
  one_smul z := ext (fun i => by change z (i*1) = z i; rw [mul_one])
  mul_smul g h z := ext (fun i => by change z (i*(g*h)) = z (i*g*h); rw [mul_assoc])

def see (z : Name J p) := z 1

@[simp] theorem move (z : Name J p) (g i : J) : (g • z) i = z (i*g) := rfl
@[simp] theorem shift (z : Name J p) (g : J) : see (g • z) = z g := by simp [see]

theorem reads (v : J) : Reads J (see (J := J) (p := p)) (fun z => z v) := by
  simpa only [shift] using (reads_id J (see (J := J) (p := p))).move v

end Name

end SolvableHyperfinite.Charts
