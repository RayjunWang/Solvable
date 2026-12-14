import SolvableProof.Transport
import SolvableProof.Ambient
import SolvableProof.LogBorel

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]


/-- An ambient countable Borel relation containing the action, equipped with
equivariant recurrent activation data. -/
structure Sys (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    extends Log G X, Ambient X where
  orbit : ∀ g : G, ∀ x : X, link x (g • x)
  live : ∀ x, toLog.Recurs x

namespace Sys

variable (D : Sys G X)

structure Move (N : ℕ) (x : X) (g : G) (y : X) : Prop where
  ambient : D.link x y
  pass : D.P N y (g • x)

structure Goes (x : X) (g : G) (y : X) : Prop where
  ambient : D.link x y
  pass : D.Tail y (g • x)

structure J (p : ℕ) (x : X) (g : G) (y : X) : Prop where
  front : D.Move (12^p) x g y
  back : D.Move (12^p) y g⁻¹ x
  len : D.L.len g ≤ p
  small : p = 0 → x = y ∧ g = 1

def U (p : ℕ) (x y : X) := ∃ g, D.J p x g y
def E (x y : X) := ∃ g, D.Goes x g y

variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}

theorem Move.goes (h : D.Move N x g y) : D.Goes x g y := ⟨h.ambient,h.pass.tail⟩

theorem Move.refl (D : Sys G X) (x : X) (N) : D.Move N x 1 x :=
  ⟨D.refl,by rw [one_smul]; exact .refl _ _ _⟩

theorem Move.mono (h : D.Move N x g y) (hle : N ≤ M) : D.Move M x g y :=
  ⟨h.ambient,h.pass.larger hle⟩

theorem Move.rev (h : D.Move N x g y) : D.Move (2*N+D.L.len g) y g⁻¹ x := by
  have hp := h.pass.symm.shift g⁻¹
  rw [inv_smul_smul, D.L.len_inv] at hp
  exact ⟨D.toAmbient.rev h.ambient,hp⟩

theorem Move.join (h : D.Move N x g y) (k : D.Move M y f z) :
    D.Move (2 * max M (2*N+D.L.len f)) x (f*g) z := by
  refine ⟨D.toAmbient.join h.ambient k.ambient,?_⟩
  rw [mul_smul]
  exact k.pass.chain (h.pass.shift f)

theorem Goes.witness (h : D.Goes x g y) : ∃ n, D.Move n x g y := by
  obtain ⟨n,_,hn⟩ := h.pass
  exact ⟨n,h.ambient,hn⟩

theorem Goes.refl (D : Sys G X) (x : X) : D.Goes x 1 x := (Move.refl D x 1).goes

theorem Goes.rev (h : D.Goes x g y) : D.Goes y g⁻¹ x := by
  obtain ⟨n,hn⟩ := h.witness
  exact hn.rev.goes

theorem Goes.join (h : D.Goes x g y) (k : D.Goes y f z) : D.Goes x (f*g) z := by
  obtain ⟨n,hn⟩ := h.witness
  obtain ⟨m,hm⟩ := k.witness
  exact (hn.join hm).goes

theorem Move.j (h : D.Move N x g y) (hp : 1 ≤ p) (hl : 2*N+D.L.len g ≤ p) :
    D.J p x g y := by
  have hw : p ≤ 12^p := p.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  exact ⟨h.mono (by omega),h.rev.mono (by omega),by omega,by omega⟩

theorem Goes.cost (h : D.Goes x g y) : ∃ p, D.J p x g y := by
  obtain ⟨n,hn⟩ := h.witness
  exact ⟨_,hn.j (p := 2*n+D.L.len g+1) (by omega) (by omega)⟩

theorem action (D : Sys G X) (g : G) (x : X) (N : ℕ) : D.Move N x g (g • x) :=
  ⟨D.orbit _ _,.refl _ _ _⟩

theorem J.refl (D : Sys G X) (x : X) (p : ℕ) : D.J p x 1 x := by
  refine ⟨Move.refl _ _ _,?_,by rw [D.L.len_one]; omega,fun _ => ⟨rfl,rfl⟩⟩
  rw [inv_one]
  exact Move.refl _ _ _

theorem J.rev (h : D.J p x g y) : D.J p y g⁻¹ x := by
  refine ⟨h.back, by rw [inv_inv]; exact h.front, by rw [D.L.len_inv]; exact h.len,?_⟩
  intro e
  exact ⟨(h.small e).1.symm,by rw [(h.small e).2,inv_one]⟩

theorem J.mono (h : D.J p x g y) (hp : p ≤ q) : D.J q x g y :=
  have hw := Nat.pow_le_pow_right (n := 12) (by decide) hp
  ⟨h.front.mono hw,h.back.mono hw,h.len.trans hp,fun _ => h.small (by omega)⟩

theorem J.product (hp : 1 ≤ p) (hq : 1 ≤ q) (h : D.J p x g y) (k : D.J q y f z) :
    D.Move (12^(p+q)) x (f*g) z := by
  let r := max p q
  have ht : r+1 ≤ p+q := by unfold r; omega
  have hu : 12^(r+1) ≤ (12:ℕ)^(p+q) := Nat.pow_le_pow_right (by decide) ht
  rw [pow_succ] at hu
  have hr : r ≤ 12^r := r.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  have h₁ := h.mono (show p ≤ r from le_max_left _ _)
  have h₂ := k.mono (show q ≤ r from le_max_right _ _)
  have hl := h₂.len
  exact (h₁.front.join h₂.front).mono (by omega)

theorem J.join (h : D.J p x g y) (k : D.J q y f z) : D.J (p+q) x (f*g) z := by
  by_cases hp : p = 0
  · obtain ⟨rfl,rfl⟩ := h.small hp
    rw [hp,zero_add,mul_one]
    exact k
  by_cases hq : q = 0
  · obtain ⟨rfl,rfl⟩ := k.small hq
    rw [hq,add_zero,one_mul]
    exact h
  have hl := h.len
  have hr := k.len
  refine ⟨h.product (by omega) (by omega) k,?_,
    (D.L.len_mul _ _).trans (by omega),by omega⟩
  rw [mul_inv_rev,add_comm]
  exact k.rev.product (by omega) (by omega) h.rev

end Sys
end SolvableHyperfinite
