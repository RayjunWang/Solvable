import SolvableProof.Choice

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

namespace Trials

variable {s : Serial J} {l c : J → ℕ} {Q : J → Job D I} {i j : J}
  (V : Trials H s l Q c b)

variable [Finite I] {V} {P : V.Past i} {f : X → ℕ}

theorem History.separates (a : V.History i P f) : a.result.Separates (V.need i P) := by
  intro r j x g y hx hy e hg he
  let j' := Layer.two (m := 2*b*(Q i).count r) (n := b*(Q i).count r) (by rw [mul_assoc]) j
  have h₁ : V.kind i P f x = j'.1 := hx.1
  have h₂ : V.kind i P f y = j'.1 := hy.1
  have ht : H.travel (V.old i P) (l i) x y :=
    request_path (s := s) (Q := Q) (i := i) (Y := fun j hj => (P j hj).Y) e
  have hb := a.speed.band_eq ht (h₁.trans h₂.symm)
  have hxy : V.pick i P f x = V.pick i P f y := by
    unfold pick number choice
    rw [hb]
  have hx' : (((V.stage i (V.pick i P f x)).layer (some r)).F.atI j'.2).dom x :=
    hx.2.2.2
  have hy' : (((V.stage i (V.pick i P f y)).layer (some r)).F.atI j'.2).dom y :=
    hy.2.2.2
  rw [← hxy] at hy'
  exact ⟨h₁,h₂,hxy,(V.valid (i,V.pick i P f x)).2.2 (some r) j'.2 hx' hy'
    (a.test (a.pick_le x) e) hg he⟩

theorem History.ready (a : V.History i P f) : V.Ready i P a.selected :=
  ⟨⟨a.control,a.covers,a.separates⟩,a.updates,
    fun j h x => (a.above j h x).trans (le_max_left _ _)⟩

theorem dischargeTrials (V : Trials H s l Q c b) :
    ∃ A : ∀ i, Answer (Q i) (2*b), Success s H Q l A := by
  have step : ∀ i (P : V.Past i), (∀ j (hj : s.Before j i),
      V.Ready j (fun k hk => P k (s.trans hk hj)) (P j hj)) →
      ∃ A, V.Ready i P A := by
    intro i P h
    obtain ⟨f,hf⟩ := V.history i P h
    exact ⟨_,hf.ready⟩
  obtain ⟨F,hF⟩ := s.fill (A := V.Picked) V.Ready step
  exact ⟨fun i => (F i).Y,fun i => (hF i).1⟩

end Trials

/-- The simultaneous assertion at one depth of the finite game. -/
def Simultaneous (H : Home D) (ss : List (Scale G)) :=
  ∀ (I J : Type) [Finite I] (s : Serial J) (Q : J → Job D I) (l : J → ℕ),
    (∀ i, Plays H ss (Q i)) → ∃ A : ∀ i, Answer (Q i) (2^ss.length), Success s H Q l A

/-- The number of families on the discarded level is fixed for all trials
of each problem, so the exceptions form a small set. -/
theorem eliminate {ss : List (Scale G)} (ih : Simultaneous H ss)
    [Finite I] (s : Serial J) (Q : J → Job D I) (l c : J → ℕ)
    (h : ∀ i, Plays H ss ((Q i).add (c i))) :
    ∃ A : ∀ i, Answer (Q i) (2*2^ss.length), Success s H Q l A := by
  obtain ⟨P⟩ := schedule s l
  obtain ⟨t,ht⟩ := s.numbering P.limit
  obtain ⟨Y,hY⟩ := ih (Option I) (J × ℕ) t (extra Q c) (fun p => depth (l p.1) p.2)
    (fun a => h a.1)
  let V : Trials H s l Q c (2^ss.length) := ⟨P,t,ht,Y,hY⟩
  exact V.dischargeTrials

end Merge

end Sys
end SolvableHyperfinite
