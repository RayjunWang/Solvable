import SolvableProof.Serial

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

namespace Serial
variable {I : Type} (s : Serial I)

def Ordered (b : I → ℕ → ℕ) (t : Serial (I × ℕ)) :=
  (∀ i u j v, s.Before j i → v ≤ b i u → t.Before (j,v) (i,u)) ∧
  ∀ i u v, v < u → t.Before (i,v) (i,u)

/-- Refine a countable task order with countably many copies of each task,
respecting all requested finite prefixes. -/
theorem numbering (b : I → ℕ → ℕ) : ∃ t, s.Ordered b t := by
  let spec (i : I) (f : ∀ j, s.Before j i → ℕ → ℕ) (g : ℕ → ℕ) : Prop :=
    (∀ u, ∃ k, g u = Nat.pair (Nat.pair (s.num i) u) k) ∧
    StrictMono g ∧ ∀ u j hj v, v ≤ b i u → f j hj v < g u
  have step : ∀ i (f : ∀ j, s.Before j i → ℕ → ℕ), ∃ g, spec i f g := by
    intro i f
    let B := fun u => (s.prev i).attach.sup fun j =>
      (Finset.range (b i u+1)).sup (f j.val (s.mem.mp j.property))
    have hb (u j hj v) (h : v ≤ b i u) : f j hj v ≤ B u := by
      have he := Finset.le_sup (f := fun j : s.prev i =>
        (Finset.range (b i u+1)).sup (f j.val (s.mem.mp j.property)))
        (Finset.mem_attach (s.prev i) ⟨j,s.mem.mpr hj⟩)
      exact le_trans (Finset.le_sup (f := f j hj)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le h))) he
    let g : ℕ → ℕ := Nat.rec (Nat.pair (Nat.pair (s.num i) 0) (B 0+1))
      (fun u v => Nat.pair (Nat.pair (s.num i) (u+1)) (v+B (u+1)+1))
    refine ⟨g,?_,strictMono_nat_of_lt_succ ?_,?_⟩
    · intro u
      cases u <;> exact ⟨_,rfl⟩
    · intro u
      exact lt_of_lt_of_le (show g u < g u+B (u+1)+1 by omega) (Nat.right_le_pair _ _)
    · intro u j hj v hv
      apply lt_of_le_of_lt (hb u j hj v hv)
      cases u with
      | zero => exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.right_le_pair _ _)
      | succ u => exact lt_of_lt_of_le (show B (u+1) < g u+B (u+1)+1 by omega) (Nat.right_le_pair _ _)
  obtain ⟨a,ha⟩ := s.fill (A := fun _ => ℕ → ℕ) spec (fun i f _ => step i f)
  have hinj : Function.Injective (fun p : I × ℕ => a p.1 p.2) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change a i u = a j v at h
    obtain ⟨k,hk⟩ := (ha i).1 u
    obtain ⟨l,hl⟩ := (ha j).1 v
    rw [hk,hl,Nat.pair_eq_pair,Nat.pair_eq_pair] at h
    exact Prod.ext (s.inj h.1.1) h.1.2
  exact ⟨⟨_,hinj⟩, fun i u j v hj hv => (ha i).2.2 u j hj v hv,
    fun i _ _ h => (ha i).2.1 h⟩

end Serial

end SolvableHyperfinite
