import SolvableProof.Small
import SolvableProof.Test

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

/-- Auxiliary increasing equivalences may link points outside E.
They partition the space into classes on which planning data are bounded. -/
structure Home (D : Sys G X) where
  row : ℕ → Part D.toAmbient
  mono : ∀ ⦃n m⦄, n ≤ m → (row n).nest (row m)
  cover : ∀ ⦃x y⦄, D.E x y → ∃ n, row n x y

variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Home

def trivial (D : Sys G X) : Home D where
  row _ := Part.full _
  mono _ _ _ := Part.nest.refl _
  cover _ _ h := ⟨0,h.ambient⟩

def ball (H : Home D) (p : ℕ) : Test D.toAmbient where
  rel x y := D.U p x y ∧ H.row p x y
  br := (D.br_u p).both (H.row p).br
  ambient _ _ h := h.1.ambient
  self _ := ⟨U.refl _ _ _, (H.row p).refl _⟩
  rev _ _ h := ⟨h.1.rev,(H.row p).rev h.2⟩

theorem up (H : Home D) (h : n ≤ m) : H.ball n ≤ H.ball m :=
  fun _ _ e => ⟨e.1.mono h,H.mono h e.2⟩

theorem add (H : Home D) (h : H.ball n x y) (k : H.ball m y z) :
    H.ball (n+m) x z :=
  ⟨h.1.join k.1,(H.row _).join (H.mono (by omega) h.2) (H.mono (by omega) k.2)⟩

theorem zero (H : Home D) (h : H.ball 0 x y) : x = y := h.1.zero

theorem cost (H : Home D) (h : D.E x y) : ∃ n, H.ball n x y := by
  obtain ⟨n,hn⟩ := h.cost
  obtain ⟨m,hm⟩ := H.cover h
  exact ⟨n+m,hn.mono (by omega),H.mono (by omega) hm⟩

theorem along (H : Home D) (h : (H.ball p).path n x y) : H.ball (n*p) x y := by
  induction n generalizing x with
  | zero => rw [Test.path_zero h]; exact (H.ball _).self _
  | succ n ih =>
    obtain ⟨u,hu,hv⟩ := h
    rw [Nat.succ_mul,add_comm]
    exact H.add hu (ih hv)

theorem power_le (H : Home D) (n p : ℕ) :
    (H.ball p).power n ≤ H.ball (n*p) := fun _ _ h => H.along h

/-- Control of images of individual bounded sets. -/
def Controls (H : Home D) (R : Test D.toAmbient) :=
  ∀ x p, ∃ m, ∀ ⦃y z⦄, H.ball p x y → R y z → H.ball m x z

theorem Controls.limited (h : H.Controls R) : D.Limited R.rel := by
  intro x
  obtain ⟨m,hm⟩ := h x 0
  exact ⟨m,fun _ e => (hm ((H.ball 0).self _) e).1⟩

theorem Controls.e (h : H.Controls R) (hxy : R x y) : D.E x y := by
  obtain ⟨_,hk⟩ := h.limited x
  exact (hk _ hxy).e

theorem Controls.sub (h : H.Controls R) (k : S ≤ R) : H.Controls S := by
  intro x p
  obtain ⟨n,hn⟩ := h x p
  exact ⟨n,fun _ _ a b => hn a (k b)⟩

theorem controls_ball (H : Home D) (n) : H.Controls (H.ball n) :=
  fun _ p => ⟨p+n,fun _ _ h k => H.add h k⟩

theorem controls_diag (H : Home D) : H.Controls (Part.diag D.toAmbient).test :=
  (H.controls_ball 0).sub (fun x y h => by
    change x = y at h
    rw [h]
    exact (H.ball _).self _)

theorem Controls.sum (h : H.Controls R) (k : H.Controls S) : H.Controls (R.sum S) := by
  intro x p
  obtain ⟨n,hn⟩ := h x p
  obtain ⟨m,hm⟩ := k x p
  refine ⟨max n m,?_⟩
  rintro y z a (b|b)
  · exact H.up (le_max_left _ _) (hn a b)
  · exact H.up (le_max_right _ _) (hm a b)

theorem Controls.via (h : H.Controls R) (k : H.Controls S) : H.Controls (R.via S) := by
  intro x p
  obtain ⟨n,hn⟩ := h x p
  obtain ⟨m,hm⟩ := k x n
  obtain ⟨q,hq⟩ := h x m
  refine ⟨q,?_⟩
  rintro y z a ⟨u,v,e,f,g⟩
  exact hq (hm (hn a e) f) g

theorem Controls.power (h : H.Controls R) (n : ℕ) : H.Controls (R.power n) := by
  induction n with
  | zero => exact H.controls_diag
  | succ n ih =>
    intro x p
    obtain ⟨m,hm⟩ := h x p
    obtain ⟨q,hq⟩ := ih x m
    refine ⟨q,?_⟩
    rintro y z a ⟨u,e,f⟩
    exact hq (hm a e) f

theorem Controls.finite {I : Type*} (F : Finset I) (T : I → Test D.toAmbient)
    (h : ∀ i ∈ F, H.Controls (T i))
    (hu : ∀ ⦃x y⦄, R x y → x = y ∨ ∃ i ∈ F, T i x y) : H.Controls R := by
  intro x p
  choose b hb using fun i : F => h i i.property x p
  refine ⟨p+Finset.univ.sup b,?_⟩
  intro y z a e
  rcases hu e with rfl|⟨i,hi,he⟩
  · exact H.up (by omega) a
  · have hm := Finset.le_sup (f := b) (Finset.mem_univ (⟨i,hi⟩ : F))
    exact H.up (Nat.le_add_left_of_le hm) (hb ⟨i,hi⟩ a he)

end Home

end Sys
end SolvableHyperfinite
