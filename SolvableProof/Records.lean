import SolvableProof.Borel
import Definitions.Def_MetabelianCells
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]


/-- An equivariant system of binary records. At each date the zeroth
entry indicates activation. All other entries are read only through
the index given by the previous update. -/
structure Log (G X : Type*) [Group G] [MeasurableSpace X] where
  L : ProperIntegerLength G
  bit : X → ℕ → ℕ → Bool
  borel : ∀ t j, Measurable (fun x => bit x t j)
  default : ∀ x t, bit x t 0 ≠ true → ∀ j, bit x t j = false

namespace Log


variable (D : Log G X)

def onAt (x : X) (t : ℕ) := D.bit x t 0 = true
def Full (x : X) (t r : ℕ) := ∀ v : G, D.L.len v ≤ r → D.onAt (v • x) t

def Block (x : X) (t l R : ℕ) :=
  ∀ s, t < s+l → s ≤ t → D.Full x s R

def Recurs (x : X) :=
  ∀ C l a : ℕ, ∃ b ≥ a, ∀ t, b < t → t ≤ b+l → D.Full x t (C*t^2)

def Opening (N : ℕ) (x : X) (t : ℕ) :=
  2*N ≤ t ∧ D.Block x t N N

def Hit (N : ℕ) (x : X) (h t : ℕ) :=
  ∃ v : G, N * D.L.len v ≤ h^2 ∧ D.onAt (v • x) t

def Agree (N : ℕ) (x y : X) (h t : ℕ) :=
  ∀ v : G, N * D.L.len v ≤ h^2 →
    ∀ j, j ≤ h → D.bit (v • x) t j = D.bit (v • y) t j

/-- Reachability allows us to skip any number of intermediate updates.
The maximal-state scan reads the union of the queries of these paths. -/
inductive Reach (N : ℕ) (x : X) : ℕ → Prop
  | start {t : ℕ} (opened : D.Opening N x t) : Reach N x t
  | renew {h t : ℕ} (seen : Reach N x h) (lt : h < t) (hit : D.Hit N x h t) :
      Reach N x t

def Pass (N : ℕ) (x y : X) :=
  ∀ h, D.Reach N x h → ∀ t, h < t → D.Agree N x y h t

def P (N : ℕ) (x y : X) := D.Pass N x y ∧ D.Pass N y x
def Tail (x y : X) := ∃ N, 1 ≤ N ∧ D.P N x y

variable {D}
variable {x y z : X} {N M h t u n : ℕ} {g v : G}


theorem Full.center (hf : D.Full x t n) : D.onAt x t := by
  simpa only [one_smul] using hf 1 (by rw [D.L.len_one]; omega)

theorem Full.smaller (hf : D.Full x t n) (hm : M ≤ n) : D.Full x t M :=
  fun _ hv => hf _ (hv.trans hm)

theorem Full.translate (hf : D.Full x t n) (hm : M+D.L.len g ≤ n) :
    D.Full (g • x) t M := by
  intro v hv
  rw [smul_smul]
  exact hf _ ((D.L.len_mul _ _).trans (by omega))

theorem Full.hit (hf : D.Full x t n) (N h : ℕ) : D.Hit N x h t :=
  ⟨1,by rw [D.L.len_one]; simp,by simpa using hf.center⟩

theorem Block.last (hb : D.Block x t n M) (hp : 1 ≤ n) : D.Full x t M :=
  hb _ (by omega) le_rfl

theorem Block.part {r l : ℕ} (hb : D.Block x t n M) (hr : r ≤ M)
    (hu : u ≤ t) (hl : l+t ≤ n+u) : D.Block x u l r :=
  fun s hs ht => (hb s (by omega) (by omega)).smaller hr

theorem Block.translate (hb : D.Block x t n M) (hr : h+D.L.len g ≤ M) :
    D.Block (g • x) t n h :=
  fun s hs ht => (hb s hs ht).translate hr

theorem Opening.smaller (ho : D.Opening N x t) (hm : M ≤ N) :
    D.Opening M x t := ⟨by have := ho.1; omega,ho.2.part hm le_rfl (by omega)⟩

theorem Hit.mono (hh : D.Hit N x h t) (hm : M ≤ N) (hu : h ≤ u) :
    D.Hit M x u t := by
  obtain ⟨v,hv,hb⟩ := hh
  exact ⟨v,(Nat.mul_le_mul_right _ hm).trans (hv.trans (Nat.pow_le_pow_left hu _)),hb⟩

theorem onAt.hit (hb : D.onAt x t) (N h : ℕ) : D.Hit N x h t :=
  ⟨1,by rw [D.L.len_one]; simp,by simpa using hb⟩

theorem Agree.onAt (ha : D.Agree N x y h t) (hv : N*D.L.len v ≤ h^2) :
    D.onAt (v • x) t ↔ D.onAt (v • y) t := by
  unfold Log.onAt
  rw [ha v hv 0 (Nat.zero_le _)]

theorem Agree.hit (ha : D.Agree N x y h t) (hx : D.Hit N x h t) : D.Hit N y h t := by
  obtain ⟨v,hv,hb⟩ := hx
  exact ⟨v,hv,(ha.onAt hv).mp hb⟩

theorem Agree.symm (ha : D.Agree N x y h t) : D.Agree N y x h t :=
  fun v hv j hj => (ha v hv j hj).symm

theorem Agree.weaken (ha : D.Agree N x y h t) (hm : N ≤ M) (hu : u ≤ h) :
    D.Agree M x y u t :=
  fun v hv j hj => ha v
    ((Nat.mul_le_mul_right _ hm).trans (hv.trans (Nat.pow_le_pow_left hu _))) j (hj.trans hu)

theorem Agree.trans (ha : D.Agree N x y h t) (hb : D.Agree N y z h t) :
    D.Agree N x z h t :=
  fun v hv j hj => (ha v hv j hj).trans (hb v hv j hj)

theorem Agree.blank (hx : ¬D.Hit N x h t) (hy : ¬D.Hit N y h t) :
    D.Agree N x y h t := by
  intro v hv j _
  rw [D.default _ _ (fun b => hx ⟨v,hv,b⟩), D.default _ _ (fun b => hy ⟨v,hv,b⟩)]

theorem Reach.min (hr : D.Reach N x h) : 2*N ≤ h := by
  induction hr with
  | start ho => exact ho.1
  | renew _ ht _ ih => omega

theorem Reach.smaller (hr : D.Reach N x h) (hm : M ≤ N) : D.Reach M x h := by
  induction hr with
  | start ho => exact .start (ho.smaller hm)
  | renew _ ht hh ih => exact .renew ih ht (hh.mono hm le_rfl)

theorem Reach.active (hr : D.Reach N x h) (hn : 1 ≤ N) : ∃ v : G, D.onAt (v • x) h := by
  cases hr with
  | start ho => exact ⟨1,by simpa using (ho.2.last hn).center⟩
  | renew _ _ hh => obtain ⟨v,_,hv⟩ := hh; exact ⟨v,hv⟩

theorem Pass.larger (hp : D.Pass N x y) (hm : N ≤ M) : D.Pass M x y :=
  fun _ hr _ ht => (hp _ (hr.smaller hm) _ ht).weaken hm le_rfl

theorem P.refl (D : Log G X) (N : ℕ) (x : X) : D.P N x x := by
  have hp : D.Pass N x x := fun _ _ _ _ _ _ _ _ => rfl
  exact ⟨hp,hp⟩

theorem P.symm (hp : D.P N x y) : D.P N y x := ⟨hp.2,hp.1⟩
theorem P.larger (hp : D.P N x y) (hm : N ≤ M) : D.P M x y :=
  ⟨hp.1.larger hm,hp.2.larger hm⟩

end Log
end SolvableHyperfinite
