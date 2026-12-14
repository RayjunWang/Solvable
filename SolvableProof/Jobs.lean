import SolvableProof.Speed
import SolvableProof.Walk
import SolvableProof.Admissible
import SolvableProof.Numbering

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

/-- A finite game state. The current and earlier levels use one common
index type. No ordering on those levels is needed. -/
structure Job (D : Sys G X) (I : Type) where
  dom : X → Prop
  bm : BM dom
  count : I → ℕ
  area : I → Part D.toAmbient
  allow : I → Set G
  keep : I → Set G

def Job.refine (Q : Job D I) (H : Home D) (m : ℕ) (C L : Set G)
    (t : H.Tag m) (u : ℕ) : Job D I where
  dom x := Q.dom x ∧ t x = u
  bm := Q.bm.conj (BM.code t.adm.bm u)
  count := Q.count
  area i := (Q.area i).meet (H.row m)
  allow i := Q.allow i ∩ C
  keep i := Q.keep i ∩ L

def Job.add (Q : Job D I) (c : ℕ) : Job D (Option I) where
  dom := Q.dom
  bm := Q.bm
  count := fun i => i.elim c Q.count
  area := fun i => i.elim (Part.full _) Q.area
  allow := fun i => i.elim Set.univ Q.allow
  keep := fun i => i.elim Set.univ Q.keep

/-- Each pair in a cell carries at least one permitted translation.
The translation witnesses themselves need not be chosen measurably. -/
structure Layer (D : Sys G X) (n : ℕ) where
  F : Batch D.toAmbient n
  cert : Trace G X
  occurs : ∀ ⦃x g y⦄, cert x g y → ∃ i, F.atI i x y
  enough : ∀ i, ∀ ⦃x y⦄, F.atI i x y → ∃ g, cert x g y
  goes : ∀ ⦃x g y⦄, cert x g y → D.Goes x g y

structure Answer (Q : Job D I) (b : ℕ) where
  layer : ∀ i, Layer D (b * Q.count i)
  here : ∀ i, ∀ ⦃x⦄, (layer i).F.dom x → Q.dom x
  area : ∀ i, ∀ ⦃x g y⦄, (layer i).cert x g y → Q.area i x y
  keep : ∀ i, ∀ ⦃x g y⦄, (layer i).cert x g y → g ∈ Q.keep i

variable {Q : Job D I}

namespace Answer

def Uses (Y : Answer Q b) (x : X) (g : G) (y : X) := ∃ i, (Y.layer i).cert x g y
def covers (Y : Answer Q b) (x : X) := ∃ i, (Y.layer i).F.dom x

def Covers (Y : Answer Q b) := D.Small (fun x => Q.dom x ∧ ¬Y.covers x)
def Control (Y : Answer Q b) (H : Home D) := ∀ i, H.Controls (Y.layer i).F.test
def Budget (Y : Answer Q b) (M : ℕ) :=
  ∀ ⦃x g y⦄, Y.Uses x g y → D.Move M x g y

def Separates (Y : Answer Q b) (P : Trace G X) :=
  ∀ i, ∀ j, ∀ ⦃x g y⦄, ((Y.layer i).F.atI j).dom x → ((Y.layer i).F.atI j).dom y →
    P x g y → g ∈ Q.allow i → Q.area i x y → (Y.layer i).F.atI j x y

def Valid (Y : Answer Q b) (H : Home D) (P : Trace G X) :=
  Y.Control H ∧ Y.Covers ∧ Y.Separates P

theorem in_area (Y : Answer Q b) (i : I) (h : (Y.layer i).F.test x y) : Q.area i x y := by
  rcases h with rfl|⟨j,h⟩
  · exact (Q.area _).refl _
  obtain ⟨g,hg⟩ := (Y.layer i).enough _ h
  exact Y.area _ hg

theorem used (Y : Answer Q b) (h : Y.Uses x g y) : D.Goes x g y := by
  obtain ⟨_,h⟩ := h
  exact (Y.layer _).goes h

theorem controlled {L C : Set G} {t : H.Tag m} {u N : ℕ}
    {Y : Answer (Q.refine H m C L t u) b} (hL : L.Finite) (h : Y.Budget N) :
    Y.Control H := by
  obtain ⟨p,hp⟩ := D.moves_bounded hL.toFinset N
  intro i
  apply (H.controls_ball (m+p)).sub
  apply Batch.test_le
  intro j x y e
  obtain ⟨g,hg⟩ := (Y.layer i).enough j e
  have hu := (hp (hL.mem_toFinset.mpr (Y.keep i hg).2) (h ⟨i,hg⟩)).u
  exact ⟨hu.mono (by omega),H.mono (by omega) (Y.area _ hg).2⟩

end Answer

/-- Finite-stage strategy, with the last stage making actual Borel cells.
Only one common group bound is needed at any round. -/
def Plays (H : Home D) : List (Scale G) → {I : Type} → Job D I → Prop
  | [], _, Q => ∀ (m : ℕ) (C : Set G), C.Finite → ∀ N : ℕ,
      ∃ t : H.Tag m, ∀ u : ℕ, ∃ L : Set G, L.Finite ∧
      ∃ Y : Answer (Q.refine H m C L t u) 1, (∃ M, Y.Budget M) ∧
        Y.Covers ∧ Y.Separates (D.Move N)
  | B :: tail, _, Q => ∀ (m : ℕ) (C : Set G), B.ok C →
      ∃ t : H.Tag m, ∀ u : ℕ, ∃ L : Set G, B.ok L ∧ ∃ c : ℕ,
        Plays H tail ((Q.refine H m C L t u).add c)

end Merge

end Sys
end SolvableHyperfinite
