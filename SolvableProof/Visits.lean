import SolvableProof.Divide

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

namespace Visits

variable {k : ℕ} (V : ℕ → Test D.toAmbient) (F : ℕ → Batch D.toAmbient k)

/-- A bound independent of the family index. -/
def bound : ℕ → Test D.toAmbient
  | 0 => (Part.diag _).test
  | n+1 => ((bound n).via (V n)).via (F n).test

def shell (n : ℕ) := (bound V F n).via (V n)

theorem control (hv : ∀ n, H.Controls (V n)) (hf : ∀ n, H.Controls (F n).test)
    (n) : H.Controls (bound V F n) := by
  induction n with
  | zero => exact H.controls_diag
  | succ n ih => exact (ih.via (hv n)).via (hf n)

def Far : Prop := ∀ n, (F n).Apart ((shell V F n).power 2).rel

def State (n : ℕ) := {R : Part D.toAmbient // R.test ≤ bound V F n}

variable (hs : Far V F)

def zone (I : State V F n) := I.val.test.via (V n)

theorem zone_le (I : State V F n) : zone V F I ≤ shell V F n :=
  Test.via_mono I.property le_rfl

include hs in
theorem sep (I : State V F n) (i : Fin k) :
    ∀ ⦃x y z⦄, ((F n).atI i).dom x → ((F n).atI i).dom y →
      zone V F I x z → zone V F I z y → (F n).atI i x y :=
  fun _ _ _ hx hy h g => hs n i hx hy
    (Test.path_add (Test.step (zone_le V F I h)) (Test.step (zone_le V F I g)))

def wide (hs : Far V F) (I : State V F n) (i : Fin k) :=
  ((F n).atI i).expand (zone V F I) (sep V F hs I i)

include hs in
theorem stable (I : State V F n) (i : Fin k) : (wide V F hs I i).Stable I.val := by
  intro x y hx e
  obtain ⟨u,v,h,k,l⟩ := hx
  obtain ⟨a,b,ha,hb,hc⟩ := l
  exact ⟨u,v,h,k,a,b,ha,hb,I.val.join hc e⟩

def advance (hs : Far V F) (I : State V F n) (i : Fin k) : State V F (n+1) := by
  refine ⟨(wide V F hs I i).absorb _ (stable V F hs I i),?_⟩
  intro x y h
  rw [bound]
  rcases h with ⟨a,b,ha,hb,hc⟩ | ⟨_,h⟩
  · exact ⟨a,b,zone_le V F I ha,Or.inr ⟨i,hb⟩,zone_le V F I hc⟩
  · exact Test.via_outer _ _ (Test.via_outer _ _ (I.property h))

def run (hs : Far V F) (i : Fin k) : ∀ n, State V F n
  | 0 => ⟨Part.diag _,le_refl _⟩
  | n+1 => advance V F hs (run hs i n) i

include hs in
theorem nested (i : Fin k) (hn : n ≤ m) : (run V F hs i n).val.nest (run V F hs i m).val := by
  induction m,hn using Nat.le_induction with
  | base => exact Part.nest.refl _
  | succ m _ ih =>
    apply ih.trans
    rw [run]
    exact Cell.absorb_nest _ _ (stable V F hs (run V F hs i m) i)

include hs in
theorem captures (i : Fin k) (u : X) (hu : ((F n).atI i).dom u)
    (hx : V n u x) (hy : V n u y) : (run V F hs i (n+1)).val x y := by
  rw [run]
  let I := run V F hs i n
  have hv : V n ≤ zone V F I := Test.via_inner _ _
  exact Or.inl ⟨u,u,hv ((V n).rev hx),hu,hv hy⟩

def Solved (x : X) := ∃ i, ∀ y, D.E x y → ∃ n u,
  ((F n).atI i).dom u ∧ V n u x ∧ V n u y

include hs in
theorem small (hv : ∀ n, H.Controls (V n)) (hf : ∀ n, H.Controls (F n).test) :
    D.Small (Solved V F) := by
  apply Small.count
  intro i
  apply small_increasing (fun n => (run V F hs i n).val) (fun _ _ h => nested V F hs i h)
  · exact fun n => ((control V F hv hf n).sub (run V F hs i n).property).limited
  intro x h y e
  obtain ⟨n,u,hu,hx,hy⟩ := h _ e
  exact ⟨_,captures V F hs i u hu hx hy⟩

end Visits

end Sys
end SolvableHyperfinite
