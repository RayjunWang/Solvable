import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WellFounded
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

/-- A countable list of tasks with a finite past at each task. -/
structure Serial (I : Type) where
  num : I → ℕ
  inj : Function.Injective num

namespace Serial
variable {I : Type} (s : Serial I)

def Before (i j : I) := s.num i < s.num j

theorem wf : WellFounded s.Before := InvImage.wf s.num Nat.lt_wfRel.wf

def prev (j : I) : Finset I :=
  (Set.finite_lt_nat (s.num j) |>.preimage s.inj.injOn).toFinset

@[simp] theorem mem {i j : I} : i ∈ s.prev j ↔ s.Before i j := Set.Finite.mem_toFinset _

theorem trans {a b c : I} (h : s.Before a b) (k : s.Before b c) :
    s.Before a c := Nat.lt_trans h k

theorem greatest (j : I) (h : (s.prev j).Nonempty) :
    ∃ i, s.Before i j ∧ ∀ k, s.Before k j → k = i ∨ s.Before k i := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (s.prev j) s.num h
  refine ⟨i,s.mem.mp hi,?_⟩
  intro k hk
  rcases (hm k (s.mem.mpr hk)).eq_or_lt with e|e
  · exact Or.inl (s.inj e)
  · exact Or.inr e

def nat : Serial ℕ := ⟨id,fun _ _ e => e⟩

/-- Recursively solve constraints with access only to the preceding answers. -/
theorem fill {A : I → Type*}
    (OK : ∀ i, (∀ j, s.Before j i → A j) → A i → Prop)
    (can : ∀ i (old : ∀ j, s.Before j i → A j),
      (∀ j (hj : s.Before j i), OK j (fun k hk => old k (s.trans hk hj)) (old j hj)) →
      ∃ a, OK i old a) :
    ∃ a : ∀ i, A i, ∀ i, OK i (fun j _ => a j) (a i) := by
  have localSol : ∀ i, ∃ a : ∀ j, s.num j ≤ s.num i → A j,
      ∀ j (hj : s.num j ≤ s.num i),
        OK j (fun k hk => a k (le_trans (Nat.le_of_lt hk) hj)) (a j hj) := by
    intro i
    induction i using s.wf.induction with
    | h i ih =>
      by_cases h : (s.prev i).Nonempty
      · obtain ⟨j,hj,hg⟩ := s.greatest i h
        obtain ⟨b,hb⟩ := ih j hj
        have le (k) (hk : s.Before k i) : s.num k ≤ s.num j :=
          (hg k hk).elim (fun e => by rw [e]) Nat.le_of_lt
        obtain ⟨c,hc⟩ := can i (fun k hk => b k (le k hk))
          (fun k hk => hb k (le k hk))
        let a : ∀ k, s.num k ≤ s.num i → A k := fun k hk =>
          if e : k = i then e.symm ▸ c else b k (le k (lt_of_le_of_ne hk (mt (fun e => s.inj e) e)))
        have eq (k) (hk : s.Before k i) (hl) : a k hl = b k (le k hk) :=
          dif_neg (show k ≠ i by intro e; subst k; exact Nat.lt_irrefl _ hk)
        refine ⟨a,?_⟩
        intro k hk
        by_cases he : k = i
        · subst k
          have ee : a i hk = c := by simp [a]
          rw [ee]
          convert hc using 1
          funext j hj
          exact eq j hj (Nat.le_of_lt hj)
        · have hl : s.Before k i := lt_of_le_of_ne hk (mt (fun e => s.inj e) he)
          rw [eq _ hl hk]
          convert hb k (le k hl) using 1
          funext l hm
          exact eq l (s.trans hm hl) (Nat.le_of_lt (s.trans hm hl))
      · have hn (j) (hj : s.Before j i) : False := h ⟨j,s.mem.mpr hj⟩
        obtain ⟨a,ha⟩ := can i (fun j h => (hn j h).elim) (fun j h => (hn j h).elim)
        have eq (j) (hj : s.num j ≤ s.num i) : j = i :=
          s.inj (le_antisymm hj (le_of_not_gt (hn j)))
        refine ⟨fun j h => (eq j h).symm ▸ a,?_⟩
        intro j hj
        obtain rfl := eq j hj
        convert ha using 1
        funext k hk
        exact (hn k hk).elim
  let default : ∀ i, A i := fun i => (localSol i).choose i le_rfl
  let step := fun i (b : ∀ j, s.Before j i → A j) =>
    if h : ∃ a, OK i b a then h.choose else default i
  let out := s.wf.fix step
  refine ⟨out,?_⟩
  intro i
  induction i using s.wf.induction with
  | h i ih =>
    have h := can i (fun j _ => out j) ih
    have e : out i = step i (fun j _ => out j) := WellFounded.fix_eq _ _ _
    rw [e]
    simpa only [step,dif_pos h] using h.choose_spec

end Serial
end SolvableHyperfinite
