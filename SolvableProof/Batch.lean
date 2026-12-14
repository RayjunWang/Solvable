import SolvableProof.Cell

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

/-- Finitely many families with their indices kept separate. -/
structure Batch (A : Ambient X) (n : ℕ) where
  atI : Fin n → Cell A

namespace Batch

variable (F : Batch A n) {R : Test A}

def dom (x : X) := ∃ i, (F.atI i).dom x
def Apart (R : PairRel X) := ∀ i, (F.atI i).Apart R

theorem bm : BM F.dom := BM.ex fun i => (F.atI i).bm

def empty (A : Ambient X) (n : ℕ) : Batch A n := ⟨fun _ => .empty A⟩

def cut {P : X → Prop} (h : BM P) : Batch A n := ⟨fun i => (F.atI i).cut h⟩

theorem cut_dom {P : X → Prop} (h : BM P) : (F.cut h).dom x ↔ P x ∧ F.dom x := by
  simp only [dom,cut,Cell.cut_dom,exists_and_left]

theorem cut_apart {P : X → Prop} (h : BM P) {T : PairRel X} (hs : F.Apart T) :
    (F.cut h).Apart T := by
  intro i x y hx hy e
  exact ⟨hx.1,hy.1,hs i hx.2.2 hy.2.2 e⟩

def expand (R : Test A) (h : ∀ i, ∀ ⦃x y z⦄, (F.atI i).dom x → (F.atI i).dom y →
    R x z → R z y → F.atI i x y) : Batch A n := ⟨fun i => (F.atI i).expand R (h i)⟩

theorem expand_dom {h} : (F.expand R h).dom x ↔ ∃ y, R x y ∧ F.dom y := by
  simp only [dom,expand,Cell.expand_dom,Cell.Near]
  constructor
  · rintro ⟨i,y,a,b⟩
    exact ⟨y,a,i,b⟩
  · rintro ⟨y,a,i,b⟩
    exact ⟨i,y,a,b⟩

def wins (i : Fin n) (x : X) := (F.atI i).dom x ∧ ∀ j, j < i → ¬(F.atI j).dom x

theorem bm_wins (i : Fin n) : BM (F.wins i) :=
  (F.atI i).bm.conj (BM.all fun j => (BM.const _).imp (F.atI j).bm.neg)

theorem winner (h : F.dom x) : ∃ i, F.wins i x := by
  let S := Finset.univ.filter fun i => (F.atI i).dom x
  obtain ⟨i,hi⟩ := h
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨S.min' hs,(Finset.mem_filter.mp (S.min'_mem hs)).2,?_⟩
  intro j hj h
  exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem unique {i j : Fin n} (h : F.wins i x) (k : F.wins j x) : i = j :=
  le_antisymm (le_of_not_gt fun e => h.2 _ e k.1) (le_of_not_gt fun e => k.2 _ e h.1)

variable [MeasurableEq X]

def test : Test A where
  rel x y := x = y ∨ ∃ i, F.atI i x y
  br := BR.diag.disj (BM.ex fun i => (F.atI i).br)
  ambient _ _ h := by rcases h with rfl|⟨i,e⟩; exact A.refl; exact (F.atI i).ambient e
  self _ := Or.inl rfl
  rev _ _ h := by rcases h with rfl|⟨i,e⟩; exact Or.inl rfl; exact Or.inr ⟨i,(F.atI i).rev e⟩

theorem cut_le {P : X → Prop} (h : BM P) : (F.cut h).test ≤ F.test := by
  rintro _ _ (rfl|⟨i,e⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨i,e.2.2⟩

theorem expand_le {h} : (F.expand R h).test ≤ R.via F.test := by
  rintro _ _ (rfl|⟨i,a,b,hx,hy,hz⟩)
  · exact (R.via F.test).self _
  · exact ⟨a,b,hx,Or.inr ⟨i,hy⟩,hz⟩

theorem test_le (h : ∀ i, ∀ ⦃x y⦄, F.atI i x y → R x y) : F.test ≤ R := by
  rintro _ _ (rfl|⟨i,e⟩)
  · exact R.self _
  · exact h i e

def select : Part A where
  rel x y := x = y ∨ ∃ i, F.wins i x ∧ F.wins i y ∧ F.atI i x y
  br := BR.diag.disj (BM.ex fun i =>
    ((F.bm_wins i).pull measurable_fst).conj
      (((F.bm_wins i).pull measurable_snd).conj (F.atI i).br))
  ambient _ _ h := by rcases h with rfl|⟨i,_,_,e⟩; exact A.refl; exact (F.atI i).ambient e
  equiv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro _ _ (rfl|⟨i,h,k,e⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i,k,h,(F.atI i).rev e⟩
    · intro x y z h k
      rcases h with rfl|⟨i,a,b,c⟩
      · exact k
      rcases k with rfl|⟨j,d,e,f⟩
      · exact Or.inr ⟨_,a,b,c⟩
      obtain rfl := F.unique b d
      exact Or.inr ⟨i,a,e,(F.atI i).join c f⟩

theorem select_le : F.select.test ≤ F.test := by
  rintro x y (rfl|⟨i,_,_,h⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨i,h⟩

theorem split (hx : F.dom x) (hy : F.dom y) (e : ¬ F.select x y) :
    ∃ i, ((F.atI i).dom x ∨ (F.atI i).dom y) ∧ ¬F.atI i x y := by
  obtain ⟨i,hi⟩ := F.winner hx
  obtain ⟨j,hj⟩ := F.winner hy
  rcases lt_trichotomy i j with h|rfl|h
  · exact ⟨i,Or.inl hi.1,fun k => hj.2 _ h ((F.atI i).dst k)⟩
  · exact ⟨i,Or.inl hi.1,fun k => e (Or.inr ⟨i,hi,hj,k⟩)⟩
  · exact ⟨j,Or.inr hj.1,fun k => hi.2 _ h ((F.atI j).src k)⟩

end Batch

end SolvableHyperfinite
