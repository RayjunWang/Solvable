import SolvableProof.Home
import Mathlib.Data.Nat.Pairing

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Home

structure Adm (H : Home D) (f : X → ℕ) : Prop where
  bm : Measurable f
  bounded : ∀ p x, ∃ b, ∀ y, H.row p x y → f y ≤ b

def maximum (H : Home D) (m : ℕ) (f : X → ℕ) (x : X) :=
  first fun b => ∀ y, H.row m x y → f y ≤ b

structure Tag (H : Home D) (m : ℕ) where
  val : X → ℕ
  adm : H.Adm val
  same : ∀ ⦃x y⦄, H.row m x y → val x = val y

instance : CoeFun (Tag H m) (fun _ => X → ℕ) := ⟨Tag.val⟩

theorem finite_bound {I : Type*} [Finite I] {p : I → ℕ → Prop}
    (h : ∀ i, ∃ n, p i n) (hu : ∀ i n m, p i n → n ≤ m → p i m) :
    ∃ n, ∀ i, p i n := by
  letI := Fintype.ofFinite I
  choose b hb using h
  exact ⟨Finset.univ.sup b,fun i => hu i _ _ (hb i) (Finset.le_sup (Finset.mem_univ i))⟩

variable {f g : X → ℕ}

theorem Adm.const (H : Home D) (n : ℕ) : H.Adm (fun _ => n) :=
  ⟨measurable_const,fun _ _ => ⟨n,fun _ _ => le_rfl⟩⟩

theorem Adm.image (ha : H.Adm f) (g : ℕ → ℕ) : H.Adm (fun x => g (f x)) := by
  refine ⟨count_map ha.bm g,?_⟩
  intro p x
  obtain ⟨n,hn⟩ := ha.bounded p x
  exact ⟨(Finset.range (n+1)).sup g,fun y e =>
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hn y e)))⟩

theorem Adm.select (ha : H.Adm f) {g : ℕ → X → ℕ}
    (hg : ∀ i, H.Adm (g i)) : H.Adm (fun x => g (f x) x) := by
  refine ⟨pick_meas (g := fun x i => g i x) ha.bm (fun i => (hg i).bm),?_⟩
  intro p x
  obtain ⟨n,hn⟩ := ha.bounded p x
  choose a h using fun i => (hg i).bounded p x
  exact ⟨(Finset.range (n+1)).sup a,fun y e =>
    (h _ _ e).trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hn y e))))⟩

theorem Adm.pair (ha : H.Adm f) (hb : H.Adm g) (op : ℕ → ℕ → ℕ) :
    H.Adm (fun x => op (f x) (g x)) :=
  ha.select (g := fun i x => op i (g x)) (fun i => hb.image _)

theorem Adm.sup {I : Type*} (F : Finset I) {a : I → X → ℕ}
    (h : ∀ i, H.Adm (a i)) : H.Adm (fun x => F.sup fun i => a i x) := by
  induction F using Finset.induction_on with
  | empty => simpa using Adm.const H 0
  | @insert i F hi ih =>
    simp only [Finset.sup_insert]
    exact (h i).pair ih max

theorem Adm.max_le (ha : H.Adm f) (e : H.row m x y) : f y ≤ H.maximum m f x :=
  first_spec (ha.bounded m x) _ e

theorem Adm.above (ha : H.Adm f) (m x) : f x ≤ H.maximum m f x :=
  ha.max_le ((H.row m).refl x)

theorem max_same (e : H.row m x y) (f : X → ℕ) :
    H.maximum m f x = H.maximum m f y := by
  apply congrArg first
  funext b
  exact propext (forall_congr' fun z => imp_congr ((H.row _).change e) Iff.rfl)

theorem Adm.major (ha : H.Adm f) (m : ℕ) : H.Adm (H.maximum m f) := by
  constructor
  · apply first_meas (r := fun x b => ∀ y, H.row m x y → f y ≤ b)
    intro b
    exact (H.row m).bm_all (p := fun _ y => f y ≤ b) measurable_id
      (fun _ h => BM.test (ha.bm.comp h) (· ≤ b))
  · intro p x
    obtain ⟨n,hn⟩ := ha.bounded (p+m) x
    refine ⟨n,fun y e => first_le (p := fun b => ∀ z, H.row m y z → f z ≤ b) ?_⟩
    exact fun z g => hn z ((H.row _).join (H.mono (by omega) e) (H.mono (by omega) g))

def Adm.tag (ha : H.Adm f) (m : ℕ) : H.Tag m :=
  ⟨_,ha.major m,fun _ _ e => max_same e f⟩

def Tag.const (H : Home D) (m n : ℕ) : H.Tag m :=
  ⟨_,.const H n,fun _ _ _ => rfl⟩

def Tag.pair (a : H.Tag m) (b : ℕ → H.Tag m) : H.Tag m where
  val x := Nat.pair (a x) (b (a x) x)
  adm := a.adm.pair (a.adm.select (g := fun i => (b i).val) (fun i => (b i).adm)) Nat.pair
  same x y e := by rw [a.same e,(b _).same e]

theorem Tag.unpair (a : H.Tag m) (b : ℕ → H.Tag m) (x : X) :
    (a.pair b x).unpair = (a x,b (a x) x) := by simp [Tag.pair]

end Home

end Sys
end SolvableHyperfinite
