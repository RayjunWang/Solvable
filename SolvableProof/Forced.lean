import SolvableProof.Targets

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

variable (T : ℕ → Target π) (i : Bool) (k : ℕ)

abbrev data := R.quotient (R.tests T i) k

def Good (x : X) := R.Live (R.tests T i) k x

theorem late_true (x : X) (v : J) (j : ℕ) :
    ∃ a, ∀ s ≥ a, (R.data T i k).onAt (x,v) s →
      (R.data T i k).bit (x,v) s (j+1) = true := by
  obtain ⟨b,hb⟩ := R.sufficient T i j x v
  refine ⟨b,?_⟩
  intro s hs h
  change (R.filled (R.tests T i) k).bit (x,v) _ _ = true
  by_cases hx : R.Live (R.tests T i) k x
  · rw [R.same_at _ _ (α := (x,v)) hx]
    have hh := (R.filled_on _ _ (α := (x,v)) hx s).mp h
    obtain ⟨p,hp,he⟩ := (R.lit_iff _).mp hh
    apply (R.written_iff _ _).mpr
    exact ⟨p,hp,he,hb p (hs.trans (chunk_gt hp).le) he⟩
  · simp [filled,hx]

theorem forced (x : X) (m N j : ℕ) :
    ∃ s, j+1 ≤ s ∧ ∀ v ∈ disk C.L m,
      (R.data T i k).Opening N (v • (x,1)) s ∧
      (R.data T i k).bit (v • (x,1)) (s+1) (j+1) = true := by
  let Q := R.data T i k
  let U := disk C.L m
  choose f hf using fun v : U => R.late_true T i k x v.val j
  let a := Finset.univ.sup f
  obtain ⟨b,hb,h⟩ := (Q.live (x,1)).full_late (N+m) (N+1) (a+2*N+j+1)
  let s := b+N
  have he : Q.Block (x,1) s N (N+m) := by
    intro t ht hl
    exact h t (by unfold s at *; omega) (by unfold s at *; omega)
  refine ⟨s,by unfold s; omega,?_⟩
  intro v hv
  have hw : Q.L.len v ≤ m := (mem_disk C.L m _).mp hv
  have h' : N+Q.L.len v ≤ N+m := Nat.add_le_add_left hw _
  refine ⟨⟨by unfold s; omega,he.translate h'⟩,?_⟩
  have hh : Q.onAt (v • (x,1)) (s+1) :=
    h (s+1) (by unfold s; omega) (by unfold s; omega) v (hw.trans (Nat.le_add_left _ _))
  rw [at_root] at hh ⊢
  have hg : f ⟨v,hv⟩ ≤ a := Finset.le_sup (Finset.mem_univ _)
  exact hf ⟨v,hv⟩ _ (by unfold s; omega) hh

theorem uniform (x : X) (m j : ℕ) :
    ∃ b, ∀ y, (R.data T i k).U m (x,1) (y,1) →
      R.Good T i k y → (T j).quick D b y := by
  let Q := R.data T i k
  obtain ⟨s,hs,h⟩ := R.forced T i k x m (12^m) j
  refine ⟨(Finset.range (k*(s+1+1)+1)).sup R.cost,?_⟩
  rintro y ⟨v,hv⟩ hy
  obtain ⟨hop,ht⟩ := h v hv.disk
  have he : Q.Agree (12^m) (v • (x,1)) (y,1) s (s+1) :=
    hv.front.pass.2 s (.start hop) _ (Nat.lt_succ_self _)
  have h' := he 1 (by rw [Q.L.len_one,mul_zero]; exact Nat.zero_le _) _ hs
  rw [one_smul,one_smul] at h'
  have hu : (R.filled (R.tests T i) k).bit (y,1) (s+1) (j+1) = true := h'.symm.trans ht
  rw [R.same_at _ _ (α := (y,1)) hy] at hu
  obtain ⟨p,hp,_,hp'⟩ := (R.written_iff _ _).mp hu
  exact (T j).longer (R.necessary T hp') (Finset.le_sup (f := R.cost)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)))

end Run

end Parallel
end SolvableHyperfinite
