import SolvableProof.Bounds
import SolvableProof.Sync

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

open Log

/-- Parameters fixed before any initial date is selected. -/
structure Window (D : Sys G X) (N p w : ℕ) where
  M : ℕ
  R : ℕ
  n : ℕ
  positive : 1 ≤ N
  lower : N ≤ M
  cost : 12^(p+p) ≤ M
  big : M+p+p+12*w ≤ R
  late : 2*M+N ≤ n
  enough : ∀ a s : G, D.L.len a ≤ w → D.L.len s ≤ w →
    ∀ K : Key, K.N = N → K.R = R → n ≤ K.n → D.Room K a s

theorem window_exists (D : Sys G X) (p w N : ℕ) (hN : 1 ≤ N) :
    Nonempty (Window D N p w) := by
  let M := max N (12^(p+p))
  let R := M+p+p+12*w
  choose f hf using fun a s => D.toLog.room_eventually a s N R
  let b := (disk D.L w).sup fun a => (disk D.L w).sup (f a)
  refine ⟨⟨M,R,2*M+N+b,hN,le_max_left _ _,le_max_right _ _,le_rfl,
    Nat.le_add_right _ _,?_⟩⟩
  intro a s ha hs K h₁ h₂ h₃
  have hb : f a s ≤ b :=
    (Finset.le_sup (f := f a) ((mem_disk _ _ _).mpr hs)).trans
      (Finset.le_sup (f := fun g => (disk D.L w).sup (f g)) ((mem_disk _ _ _).mpr ha))
  exact hf a s K h₁ h₂ (by omega)

variable {w t : ℕ}

def Window.key (W : Window D N p w) (i : Bool) : Key :=
  ⟨N,W.M+N,W.R,W.n,i,W.positive,by have := W.positive; omega,by have := W.late; omega⟩

def Window.candidate (W : Window D N p w) (x : X) (t : ℕ) :=
  W.n ≤ t ∧ W.M+N ∣ t ∧ ∃ y, D.U p x y ∧
    ∃ a : G, D.L.len a ≤ 12*w ∧ D.Block (a • y) t (W.M+N) W.R

def Window.firstDate (W : Window D N p w) (x : X) := first (W.candidate x)
def Window.choice (W : Window D N p w) (x : X) :=
  !parity (W.M+N) (W.firstDate x)

variable (W : Window D N p w)

theorem Window.available (x : X) : W.candidate x (W.firstDate x) := by
  obtain ⟨b,hb,h⟩ := (D.live x).full_late W.R (3*(W.M+N)) W.n
  obtain ⟨t,hl,hu,hp⟩ := (W.key false).soon b hb
  change b+(W.M+N) ≤ t at hl
  apply first_spec
  refine ⟨t,hp.1,hp.2.1,x,U.refl _ _ _,1,by rw [D.L.len_one]; omega,?_⟩
  rw [one_smul]
  exact fun _ hs ht => h _ (by omega) (ht.trans hu)

theorem Window.opening {x y : X} (hy : D.U p x y) :
    D.Opening N y (W.firstDate x) := by
  obtain ⟨ht,_,u,hu,v,hv,hb⟩ := W.available x
  obtain ⟨g,hg⟩ := hu.rev.join hy
  have hl := hg.len
  have hc := W.big
  have hd : W.M + D.L.len (g*v⁻¹) ≤ W.R := by
    have := D.L.len_mul g v⁻¹
    rw [D.L.len_inv] at this
    omega
  have hfull := hb.translate hd
  rw [mul_smul, inv_smul_smul] at hfull
  have hr := W.late
  have ho : D.Opening W.M (g • u) (W.firstDate x-N) :=
    ⟨by omega,hfull.part le_rfl (by omega) (by omega)⟩
  have hp := (hg.front.pass.larger W.cost).2
  have hn := W.lower
  have hm := W.positive
  refine ⟨by omega,?_⟩
  intro t hs hle a ha
  have he := hp _ (.start ho) t (by omega)
  have hu' := base_ball (D := D.toLog) (N := W.M) (h := W.firstDate x-N)
    (by omega) (ha.trans hn)
  exact (he.onAt hu').mp (hfull t (by omega) hle a (ha.trans hn))

theorem Window.early {x y : X} (hy : D.U p x y)
    (ha : D.L.len a ≤ w) (hs : D.L.len s ≤ w) (hg : D.L.len g ≤ w) :
    D.Early (W.key (W.choice x)) a s (g • y) (W.firstDate x) := by
  intro r hr t ht hi
  have h₁ : D.L.len (s^r*(a*g)) ≤ 12*w := by
    have hl : D.L.len (s^r) ≤ 10*w :=
      (length_zpow D.L s r).trans (Nat.mul_le_mul (by rw [abs_le] at hr; omega) hs)
    have := D.L.len_mul a g
    exact (D.L.len_mul _ _).trans (by omega)
  have hb := hi.2
  rw [smul_smul a,smul_smul] at hb
  have h₂ : W.candidate x t := ⟨hi.1.1,hi.1.2.1,y,hy,_,h₁,hb⟩
  have e := le_antisymm ht (first_le h₂)
  have h₃ : parity (W.M+N) t = !parity (W.M+N) (W.firstDate x) := hi.1.2.2
  rw [e] at h₃
  cases h : parity (W.M+N) (W.firstDate x) <;> simp [h] at h₃

end Sys
end SolvableHyperfinite
