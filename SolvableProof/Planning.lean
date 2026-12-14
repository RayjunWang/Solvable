import SolvableProof.Branch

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
variable {s : Serial J} {l : J → ℕ} {Q : J → Job D I} {ss : List (Scale G)}
  {i j : J} {u v : ℕ}

structure Prepared (H : Home D) (ss : List (Scale G)) (s : Serial J) (Q : J → Job D I)
    (l : J → ℕ) (i : J)
    (P : ∀ j, s.Before j i → Branch H ss (Q j) (l j))
    (B : Branch H ss (Q i) (l i)) : Prop where
  base : l i ≤ B.home
  past : ∀ j hj, (P j hj).home ≤ B.home
  upper : ∀ j hj, ∀ ⦃x y⦄, H.row B.home x y → (P j hj).tag y ≤ B.outer x
  disk : ∀ r, (SolvableHyperfinite.disk D.L (l i) : Set G) ⊆ B.letters r
  first : ∀ r, 12^(l i) ≤ B.den r
  lists : ∀ j hj r u, u ≤ r → (P j hj).limit u ⊆ B.letters r
  costs : ∀ j hj r u, u ≤ r → (P j hj).cap u ≤ B.den r

theorem prepare (i : J) (h : Plays H ss (Q i))
    (P : ∀ j, s.Before j i → Branch H ss (Q j) (l j)) :
    ∃ B, Prepared H ss s Q l i P B := by
  let old := fun j : s.prev i => P j.val (s.mem.mp j.property)
  let m := l i + Finset.univ.sup (fun j : s.prev i => (old j).home)
  let f := fun x => Finset.univ.sup (fun j : s.prev i => (old j).tag x)
  have hf : H.Adm f :=
    Adm.sup Finset.univ (a := fun j : s.prev i => (old j).tag.val) (fun j => (old j).tag.adm)
  let letters := fun r : ℕ => (disk D.L (l i) : Set G) ∪
    ⋃ j : s.prev i, ⋃ u : Fin (r+1), (old j).limit u
  have hl (r) : (scale ss).ok (letters r) :=
    (scale ss).union ((scale ss).finite (Finset.finite_toSet _))
      ((scale ss).unions fun j => (scale ss).unions fun u => (old j).ok_limit _)
  let den := fun r : ℕ => 12^(l i) + Finset.univ.sup fun j : s.prev i =>
    Finset.univ.sup fun u : Fin (r+1) => (old j).cap u
  obtain ⟨B,hm,ht,hL,hD⟩ := make_branch h (l i) (hf.tag m) letters hl den
  refine ⟨B,?_⟩
  constructor
  · rw [hm]; exact Nat.le_add_right _ _
  · intro j hj
    rw [hm]
    exact Nat.le_add_left_of_le (Finset.le_sup (f := fun j : s.prev i => (old j).home)
      (Finset.mem_univ (⟨j,s.mem.mpr hj⟩ : s.prev i)))
  · intro j hj x y e
    rw [hm] at e
    rw [ht]
    have ha : (P j hj).tag y ≤ f y :=
      Finset.le_sup (f := fun j : s.prev i => (old j).tag y)
        (Finset.mem_univ (⟨j,s.mem.mpr hj⟩ : s.prev i))
    exact ha.trans (hf.max_le e)
  · intro r
    rw [hL]
    exact Set.subset_union_left
  · intro r
    rw [hD]
    exact Nat.le_add_right _ _
  · intro j hj r u hu g hg
    rw [hL]
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j,s.mem.mpr hj⟩,
      Set.mem_iUnion.mpr ⟨⟨u,by omega⟩,hg⟩⟩)
  · intro j hj r u hu
    rw [hD]
    let a : s.prev i := ⟨j,s.mem.mpr hj⟩
    have h₁ := Finset.le_sup (f := fun v : Fin (r+1) => (old a).cap v)
      (Finset.mem_univ (⟨u,by omega⟩ : Fin (r+1)))
    have h₂ := Finset.le_sup (f := fun j : s.prev i => Finset.univ.sup fun v : Fin (r+1) =>
      (old j).cap v) (Finset.mem_univ a)
    exact Nat.le_add_left_of_le (h₁.trans h₂)

/-- The common refinement at this round, and an order on its subproblems. -/
structure Plan (H : Home D) (ss : List (Scale G)) (s : Serial J)
    (Q : J → Job D I) (l : J → ℕ) where
  B : ∀ i, Branch H ss (Q i) (l i)
  good : ∀ i, Prepared H ss s Q l i (fun j _ => B j) (B i)
  order : Serial (J × ℕ)
  before : s.Ordered (fun _ u => u.unpair.1) order

theorem plan_exists (s : Serial J) (Q : J → Job D I) (l : J → ℕ) (h : ∀ i, Plays H ss (Q i)) :
    Nonempty (Plan H ss s Q l) := by
  obtain ⟨B,hB⟩ := s.fill (A := fun i => Branch H ss (Q i) (l i))
    (Prepared H ss s Q l) (fun i P _ => prepare i (h i) P)
  obtain ⟨t,ht⟩ := s.numbering (fun _ u => u.unpair.1)
  exact ⟨B,hB,t,ht⟩

end Merge

end Sys
end SolvableHyperfinite
