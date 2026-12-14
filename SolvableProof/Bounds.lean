import SolvableProof.System
import SolvableProof.Sizes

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

theorem J.goes (h : D.J p x g y) : D.Goes x g y := h.front.goes
theorem Goes.e (h : D.Goes x g y) : D.E x y := ⟨g,h⟩
theorem J.u (h : D.J p x g y) : D.U p x y := ⟨g,h⟩
theorem U.e (h : D.U p x y) : D.E x y := by obtain ⟨g,h⟩ := h; exact h.goes.e

theorem E.ambient (h : D.E x y) : D.link x y := by obtain ⟨g,h⟩ := h; exact h.ambient
theorem U.ambient (h : D.U p x y) : D.link x y := h.e.ambient

theorem E.cost (h : D.E x y) : ∃ p, D.U p x y := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨p,hp⟩ := hg.cost
  exact ⟨_,hp.u⟩

theorem U.refl (D : Sys G X) (p : ℕ) (x : X) : D.U p x x := (J.refl D x p).u

theorem U.zero (h : D.U 0 x y) : x = y := by
  obtain ⟨_,h⟩ := h
  exact (h.small rfl).1

theorem U.rev (h : D.U p x y) : D.U p y x := by
  obtain ⟨_,h⟩ := h
  exact h.rev.u

theorem U.mono (h : D.U p x y) (hp : p ≤ q) : D.U q x y := by
  obtain ⟨_,h⟩ := h
  exact (h.mono hp).u

theorem U.join (h : D.U p x y) (k : D.U q y z) : D.U (p+q) x z := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.join k).u

theorem E.refl (D : Sys G X) (x : X) : D.E x x := (Goes.refl D x).e
theorem E.rev (h : D.E x y) : D.E y x := by obtain ⟨_,h⟩ := h; exact h.rev.e
theorem E.join (h : D.E x y) (k : D.E y z) : D.E x z := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.join k).e

theorem e_equiv (D : Sys G X) : Equivalence D.E :=
  ⟨E.refl D,fun h => h.rev,fun h k => h.join k⟩

theorem moves_bounded (D : Sys G X) (F : Finset G) (N) :
    ∃ p, ∀ ⦃x g y⦄, g ∈ F → D.Move N x g y → D.J p x g y := by
  refine ⟨2*N+F.sup D.L.len+1,?_⟩
  intro x g y hg h
  exact h.j (by omega) (Nat.le_succ_of_le (Nat.add_le_add_left
    (Finset.le_sup (f := D.L.len) hg) _))

theorem J.disk (h : D.J p x g y) : g ∈ disk D.L p := (mem_disk _ _ _).mpr h.len

variable [Countable G] [MeasurableEq X] (D)

theorem br_move (N : ℕ) (g : G) : BR (fun x y => D.Move N x g y) :=
  (D.toAmbient.br.conj (D.toLog.bm_p measurable_snd
    ((measurable_const_smul g).comp measurable_fst) N)).of_iff
    fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.ambient,h.pass⟩⟩

theorem br_goes (g : G) : BR (fun x y => D.Goes x g y) :=
  (D.toAmbient.br.conj (D.toLog.bm_tail measurable_snd
    ((measurable_const_smul g).comp measurable_fst))).of_iff
    fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.ambient,h.pass⟩⟩

theorem br_j (p : ℕ) (g : G) : BR (fun x y => D.J p x g y) := by
  have hc : BR (fun x y : X => p = 0 → x = y ∧ g = 1) :=
    (BM.const _).imp (BR.diag.conj (BM.const _))
  apply ((D.br_move (12^p) g).conj ((D.br_move (12^p) g⁻¹).flip.conj
    ((BM.const (D.L.len g ≤ p)).conj hc))).of_iff
  exact fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.front,h.back,h.len,h.small⟩⟩

theorem br_u (p) : BR (D.U p) := BM.ex (r := fun z : X × X => fun g => D.J p z.1 g z.2)
  (D.br_j p)

theorem br_e : BR D.E := BM.ex (r := fun z : X × X => fun g => D.Goes z.1 g z.2) D.br_goes

end Sys
end SolvableHyperfinite
