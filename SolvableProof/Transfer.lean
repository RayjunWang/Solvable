import SolvableProof.FirstBlock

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

variable [Countable G] [MeasurableEq X] {w : ℕ}
open Log

theorem Window.bm_choice (W : Window D N p w) : Measurable W.choice := by
  have hf : Measurable W.firstDate := by
    apply first_meas (r := W.candidate)
    intro t
    apply (BM.const _).conj
    apply (BM.const _).conj
    apply D.toAmbient.exists_of (f := id) measurable_id
    · exact fun _ _ h => h.1.ambient
    · intro f hf
      exact ((D.br_u _).pull measurable_id hf).conj
        (BM.ex fun g => (BM.const _).conj ((D.toLog.bm_block t _ _).pull
          ((measurable_const_smul g).comp hf)))
  exact count_map hf (fun t => !parity (W.M+N) t)

def Window.safe (W : Window D N p w) (q : ℕ) (i : Bool) (z : X) :=
  ∃ x, D.U q x z ∧ W.choice x = i

theorem Window.bm_safe (W : Window D N p w) (q : ℕ) (i : Bool) : BM (W.safe q i) :=
  D.toAmbient.exists_of (f := id) measurable_id (p := fun z x => D.U q x z ∧ W.choice x = i)
    (fun _ _ h => h.1.rev.ambient)
    (fun _ hf => ((D.br_u _).pull hf measurable_id).conj (BM.code (W.bm_choice.comp hf) i))

/-- One selection works for all comparisons starting in the requested
neighborhood. The target point may lie outside that neighborhood. -/
structure Transfer (D : Sys G X) (n N : ℕ) (T : Finset G) where
  pick : X → Bool
  bm_pick : Measurable pick
  good : Bool → X → Prop
  bm_good : ∀ i, BM (good i)
  covers : ∀ ⦃x z⦄, D.U n x z → good (pick x) z
  read : Bool → X → Clock.Reading
  color : Bool → G → X → Clock.Color
  bm_read : ∀ i, Measurable (read i)
  bm_color : ∀ i s, Measurable (color i s)
  works : ∀ i s x, color i s x = color i s (s • x) → read i x = read i (s • x)
  cost : ℕ
  bound : ∀ i ⦃x y⦄, read i x = read i y → D.P cost x y
  same : ∀ i ⦃z y g a s⦄, good i z → D.Move N z g y → g ∈ T → a ∈ T → s ∈ T →
    read i (a • y) = read i (a • g • z) ∧
    color i s (a • y) = color i s (a • g • z)

theorem transfer (D : Sys G X) (n N : ℕ) (T : Finset G) : Nonempty (Transfer D n N T) := by
  obtain ⟨b,hb⟩ := D.moves_bounded T N
  let w := T.sup D.L.len
  have hw : ∀ g ∈ T, D.L.len g ≤ w := fun _ h => Finset.le_sup (f := D.L.len) h
  obtain ⟨W⟩ := window_exists D (n+b) w (N+1) (by omega)
  refine ⟨{
    pick := W.choice
    bm_pick := W.bm_choice
    good := W.safe n
    bm_good := W.bm_safe n
    covers := fun _ _ h => ⟨_,h,rfl⟩
    read := fun i => D.read (W.key i)
    color := fun i => D.paint (W.key i)
    bm_read := fun i => D.toLog.bm_read _
    bm_color := fun i => D.toLog.bm_paint _
    works := fun _ _ x h => paint_eq (D.live x) h
    cost := (W.key false).bound
    bound := fun i x y h => read_p (K := W.key i) (D.live x) (D.live y) h
    same := ?_
  }⟩
  intro i z y g a s hz hy hg ha hs
  obtain ⟨x,hx,rfl⟩ := hz
  have hxy := hx.join (hb hg hy).u
  have hzx := hx.mono (show n ≤ n+b by omega)
  have he := W.early hxy (hw _ ha) (hw _ hs) (g := 1) (by rw [D.L.len_one]; omega)
  rw [one_smul] at he
  have hS : D.Sync (W.key (W.choice x)) a s y (g • z) (W.firstDate x) :=
    ⟨W.enough _ _ (hw _ ha) (hw _ hs) _ rfl rfl le_rfl,(W.available x).1,
      (W.available x).2.1,W.opening hxy,hy.pass.larger (Nat.le_succ _),
      he,W.early hzx (hw _ ha) (hw _ hs) (hw _ hg)⟩
  exact hS.same (D.live y)

end Sys
end SolvableHyperfinite
