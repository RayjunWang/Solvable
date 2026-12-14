import SolvableProof.Eliminate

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

def scale (ss : List (Scale G)) := ss.headD (Scale.bottom G)

def Promise (H : Home D) (Q : Job D I) (N M : ℕ) : List (Scale G) → Prop
  | [] => ∃ Y : Answer Q 1, Y.Budget M ∧ Y.Covers ∧ Y.Separates (D.Move N)
  | _ :: ss => Plays H ss (Q.add M)

variable {ss : List (Scale G)} {Q : Job D I}

/-- Isolate the dependence on whether this is the final stage. -/
theorem offer (h : Plays H ss Q) (m : ℕ) (C : Set G) (hc : (scale ss).ok C) (N : ℕ) :
    ∃ t : H.Tag m, ∀ u, ∃ L, (scale ss).ok L ∧
      ∃ M, Promise H (Q.refine H m C L t u) N M ss := by
  cases ss with
  | nil =>
    rw [Plays] at h
    obtain ⟨t,ht⟩ := h m C hc N
    refine ⟨t,?_⟩
    intro u
    obtain ⟨L,hL,Y,⟨M,hM⟩,hY⟩ := ht u
    exact ⟨L,hL,M,Y,hM,hY⟩
  | cons B ss =>
    rw [Plays] at h
    exact h m C hc

/-- Data fixed before any choices from the next depth have been made.
For a nonterminal stage M records a family count. At the final stage
it is a comparison denominator. -/
structure Branch (H : Home D) (ss : List (Scale G)) (Q : Job D I) (d : ℕ) where
  home : ℕ
  outer : H.Tag home
  inner : ℕ → H.Tag home
  letters : ℕ → Set G
  den : ℕ → ℕ
  N : ℕ → ℕ
  L : ℕ → ℕ → Set G
  M : ℕ → ℕ → ℕ
  ok : ∀ r u, (scale ss).ok (L r u)
  pledge : ∀ r u, Promise H
    (Q.refine H home ((letters r)^d) (L r u) (inner r) u) (N r) (M r u) ss
  cost : ss = [] → ∀ r, ∀ ⦃P : Trace G X⦄,
    (∀ ⦃x a y⦄, P x a y → a ∈ letters r ∧ D.Move (den r) x a y) →
    ∀ ⦃x g y⦄, Walk P d x g y → D.Move (N r) x g y

namespace Branch

variable (B : Branch H ss Q d)

def tag := B.outer.pair B.inner
def limit (u : ℕ) := B.L u.unpair.1 u.unpair.2
def cap (u : ℕ) := B.M u.unpair.1 u.unpair.2
def task (u : ℕ) := Q.refine H B.home ((B.letters u.unpair.1)^d)
  (B.limit u) (B.inner u.unpair.1) u.unpair.2

theorem ok_limit (u : ℕ) : (scale ss).ok (B.limit u) := B.ok _ _
theorem next (u : ℕ) : Promise H (B.task u) (B.N u.unpair.1) (B.cap u) ss :=
  B.pledge _ _

theorem expand (x : X) : (B.tag x).unpair = (B.outer x,B.inner (B.outer x) x) :=
  B.outer.unpair _ _

theorem task_dom (x : X) : (B.task (B.tag x)).dom x ↔ Q.dom x := by
  change (Q.dom x ∧ B.inner (B.tag x).unpair.1 x = (B.tag x).unpair.2) ↔ _
  rw [B.expand]
  simp

end Branch

theorem make_branch (h : Plays H ss Q) (d : ℕ) (outer : H.Tag m)
    (letters : ℕ → Set G) (hL : ∀ r, (scale ss).ok (letters r)) (den : ℕ → ℕ) :
    ∃ B : Branch H ss Q d, B.home = m ∧ B.outer.val = outer.val ∧
      B.letters = letters ∧ B.den = den := by
  have hm : ∀ r, ∃ N, ss = [] → ∀ ⦃P : Trace G X⦄,
      (∀ ⦃x a y⦄, P x a y → a ∈ letters r ∧ D.Move (den r) x a y) →
      ∀ ⦃x g y⦄, Walk P d x g y → D.Move N x g y := by
    intro r
    cases ss with
    | nil =>
      obtain ⟨N,hN⟩ := Walk.cost D (letters r) (hL r) d (den r)
      exact ⟨N,fun _ => hN⟩
    | cons => exact ⟨0,by simp⟩
  choose N hN using hm
  choose t ht using fun r => offer h m ((letters r)^d) ((scale ss).power (hL r) d) (N r)
  choose L hL M hM using ht
  exact ⟨⟨m,outer,t,letters,den,N,L,M,hL,hM,fun h r => hN r h⟩,rfl,rfl,rfl,rfl⟩

end Merge

end Sys
end SolvableHyperfinite
