import SolvableProof.TrialPath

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

def value (V : Trials H s l Q c b) (i : J) (P : V.Past i) (f : X → ℕ) (x : X) :=
  max (f x) (H.height (V.old i P) (trial f (V.row i)) x)

theorem History.speed (a : V.History i P f) :
    H.Speed (V.old i P) (V.plan.K i+2) (V.value i P f) :=
  a.runs.raise (bm_trial a.runs.bm (V.row i))

def pick (V : Trials H s l Q c b) (i : J) (P : V.Past i) (f : X → ℕ) :=
  V.number i (V.value i P f)
def kind (V : Trials H s l Q c b) (i : J) (P : V.Past i) (f : X → ℕ) :=
  V.side i (V.value i P f)

namespace History

variable (a : V.History i P f)
include a

theorem bm_pick : Measurable (V.pick i P f) :=
  count_map a.speed.bm (choice _ _)

theorem bm_kind : Measurable (V.kind i P f) :=
  count_map a.speed.bm (stripe _ _)

theorem pick_gt (x) : V.value i P f x < V.pick i P f x :=
  choice_high _ _ _

theorem pick_le (x) : f x ≤ V.pick i P f x :=
  (le_max_left _ _).trans (a.pick_gt x).le

theorem pick_bdd (p : ℕ) (x) : ∃ n, ∀ y, H.ball p x y → V.pick i P f y ≤ n := by
  refine ⟨base (V.plan.K i+2) (l i) * ((V.plan.K i+2)*(p+1)*V.value i P f x),?_⟩
  intro y e
  exact (choice_le _ _ (a.speed.low y)).trans (Nat.mul_le_mul_left _ (a.speed.gain p (Or.inl e)))

theorem avoided (hx : ¬ H.high (V.old i P) (trial f (V.row i)) x) :
    ¬ (V.row i (V.pick i P f x)).dom x := by
  intro he
  have hh := height_avoids hx (p := V.pick i P f x) ⟨a.pick_le _,he⟩
  exact (Nat.not_le_of_gt hh) ((le_max_right _ _).trans (a.pick_gt x).le)

def piece (r : I) : Layer D (b*(Q i).count r) :=
  Layer.paste a.bm_pick fun p => (V.stage i p).layer (some r)

def select (r : I) : Layer D (2*b*(Q i).count r) :=
  Layer.split (by rw [mul_assoc]) a.bm_kind (a.piece r)

theorem select_dom (r : I) : (a.select r).F.dom x ↔
    ((V.stage i (V.pick i P f x)).layer (some r)).F.dom x :=
  (Layer.split_dom _ a.bm_kind (a.piece r)).trans
    (Layer.paste_dom a.bm_pick (fun p => (V.stage i p).layer (some r)))

def result : Answer (Q i) (2*b) where
  layer := a.select
  here r _ h := (V.stage i _).here (some r) ((a.select_dom r).mp h)
  area r _ _ _ h := (V.stage i _).area (some r) h.2.2
  keep r _ _ _ h := (V.stage i _).keep (some r) h.2.2

def selected : V.Picked i where
  h := V.value i P f
  Y := a.result
  trace _ _ _ e := by
    obtain ⟨r,h⟩ := e
    exact ⟨some r,h.2.2⟩

theorem control : a.result.Control H := by
  intro r
  have hc : H.Controls (a.piece r).F.test :=
    Layer.paste_control a.bm_pick (fun p => (V.stage i p).layer (some r)) a.pick_bdd
      (fun p => (V.valid (i,p)).1 (some r))
  apply hc.sub
  intro x y h
  exact (Layer.split_test (by rw [mul_assoc]) a.bm_kind (a.piece r) h).2

theorem covers : a.result.Covers := by
  have hh := Small.count (fun p => (V.valid (i,p)).2.1)
  apply (a.rare.or hh).sub
  rintro x ⟨hx,hn⟩
  by_cases h : H.high (V.old i P) (trial f (V.row i)) x
  · exact Or.inl h
  refine Or.inr ⟨V.pick i P f x,hx,?_⟩
  rintro ⟨r,hr⟩
  cases r with
  | none => exact a.avoided h hr
  | some r => exact hn ⟨r,(a.select_dom r).mpr hr⟩

theorem updates :
    H.Speed ((V.old i P).sum (mass a.result)) (post (V.plan.K i) (l i)) (V.value i P f) := by
  apply a.speed.update (l i)
  intro x y e
  rcases e with e|e
  · exact Or.inl e
  rcases mass_iff.mp e with rfl|⟨g,r,h⟩
  · exact Or.inr rfl
  right
  have h' : V.pick i P f x = V.pick i P f y := h.2.1
  have he : band (V.plan.K i+2) (l i) (V.value i P f x) + 1 =
      band (V.plan.K i+2) (l i) (V.value i P f y) + 1 :=
    (pow_right_strictMono₀ (base_pos _ _)).injective h'
  exact Nat.succ.inj he

end History

end Trials

end Merge

end Sys
end SolvableHyperfinite
