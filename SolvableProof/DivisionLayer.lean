import SolvableProof.Batch

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

variable [MeasurableEq X]

namespace Division

def screen (T : Test A) (R : Part A) (j : ℕ) := R.test.via (T.power (2*j))

variable {T : Test A} {R : Part A} {d b q : ℕ}

theorem screen_le (hr : R.test ≤ T) (d : ℕ) :
    screen T R d ≤ T.power (2*d+2) := by
  have hr' := le_trans hr (T.le_power (n := 1) le_rfl)
  have he := Test.via_power hr' (show T.power (2*d) ≤ T.power (2*d) from le_rfl)
  rw [show 1+2*d+1 = 2*d+2 by omega] at he
  exact he

theorem screen_left (h : screen T R d x u) (e : R y x) : screen T R d y u := by
  obtain ⟨v,w,h₁,h₂,h₃⟩ := h
  exact ⟨v,w,R.join e h₁,h₂,h₃⟩

theorem screen_next (hr : R.test ≤ T) (h : screen T R d x u)
    (e : T y x) (hl : d < b) : screen T R b y u := by
  obtain ⟨v,w,h₁,h₂,h₃⟩ := h
  refine ⟨y,w,R.refl _,?_,h₃⟩
  have h' : T.path (1+1+2*d) y w :=
    Test.path_add (Test.path_add (Test.step e) (Test.step (hr h₁))) h₂
  exact Test.path_mono h' (by omega)

structure Round (A : Ambient X) (n q : ℕ) where
  T : Test A
  input : Fin n → Part A
  leT : ∀ i, (input i).test ≤ T
  source : Batch A n
  sep : source.Apart (T.power (4*q+4)).rel

namespace Round

variable (L : Round A n q)

def bound := (L.T.power (2*q+2)).via L.source.test

theorem double (i : Fin n) (d : Fin (q+1)) :
    ∀ ⦃x y z⦄, (L.source.atI i).dom x → (L.source.atI i).dom y →
    screen L.T (L.input i) d x z → screen L.T (L.input i) d z y → L.source.atI i x y := by
  intro x y z hx hy h k
  have hh := screen_le (L.leT i) d
  exact L.sep i hx hy (Test.path_mono (Test.path_add (hh h) (hh k)) (by omega))

def layer (d : Fin (q+1)) : Batch A n :=
  ⟨fun i => (L.source.atI i).expand (screen L.T (L.input i) d) (L.double i d)⟩

def out (d : Fin (q+1)) := (L.layer d).select

theorem near (d : Fin (q+1)) (i : Fin n) :
    ((L.layer d).atI i).dom x ↔
    ∃ y, screen L.T (L.input i) d x y ∧ (L.source.atI i).dom y :=
  (L.source.atI i).expand_dom (h := L.double i d)

theorem covers (d : Fin (q+1)) (hx : L.source.dom x) : (L.layer d).dom x := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,(L.near d i).mpr ⟨x,(screen _ _ _).self _,hi⟩⟩

theorem out_le (d) : (L.out d).test ≤ L.bound := by
  refine le_trans (L.layer d).select_le ((L.layer d).test_le ?_)
  intro i x y h
  obtain ⟨a,b,ha,hb,hc⟩ := h
  have ht : screen L.T (L.input i) d ≤ L.T.power (2*q+2) :=
    le_trans (screen_le (L.leT i) d) (Test.power_le le_rfl (by omega))
  exact ⟨a,b,ht ha,Or.inr ⟨i,hb⟩,ht hc⟩

theorem saturated (d) (i : Fin n) : ((L.layer d).atI i).Stable (L.input i) := by
  intro x y h e
  obtain ⟨u,hu,hc⟩ := (L.near d i).mp h
  exact ⟨u,u,hu,hc,(screen _ _ _).rev (screen_left hu ((L.input i).rev e))⟩

theorem later {j k : Fin (q+1)} (hjk : j < k) (i : Fin n)
    (h : ((L.layer j).atI i).dom x) (e : L.T x y) : (L.layer k).atI i x y := by
  obtain ⟨v,hv,hc⟩ := (L.near j i).mp h
  exact ⟨v,v,screen_next (L.leT i) hv (L.T.self _) hjk,hc,
    (screen _ _ _).rev (screen_next (L.leT i) hv (L.T.rev e) hjk)⟩

def Charge (x y : X) (j : Fin (q+1)) (i : Fin n) :=
  (((L.layer j).atI i).dom x ∨ ((L.layer j).atI i).dom y) ∧ ¬(L.layer j).atI i x y

theorem charged (hx : L.source.dom x) (hy : L.source.dom y) {j : Fin (q+1)}
    (e : ¬L.out j x y) : ∃ i, L.Charge x y j i :=
  (L.layer j).split (L.covers j hx) (L.covers j hy) e

theorem incoming {j : Fin (q+1)} {i : Fin n} (h : L.Charge x y j i) :
    ¬L.input i x y := by
  intro e
  apply h.2
  rcases h.1 with hx|hy
  · exact L.saturated j i hx e
  · exact ((L.layer j).atI i).rev (L.saturated j i hy ((L.input i).rev e))

theorem one_charge {i : Fin n} {j k : Fin (q+1)} (e : L.T x y)
    (h : L.Charge x y j i) (g : L.Charge x y k i) : j = k := by
  have aux (a b : Fin (q+1)) (ha : L.Charge x y a i) (hb : L.Charge x y b i)
      (hl : a < b) : False := by
    apply hb.2
    rcases ha.1 with hx|hy
    · exact L.later hl i hx e
    · exact ((L.layer b).atI i).rev (L.later hl i hy (L.T.rev e))
  exact le_antisymm (le_of_not_gt (aux _ _ g h)) (le_of_not_gt (aux _ _ h g))

end Round
end Division

end SolvableHyperfinite
