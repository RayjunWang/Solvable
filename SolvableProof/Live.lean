import SolvableProof.Permanence

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

def Live (e : R.Entries i) (k : ℕ) (x : X) := (R.log e k).Recurs (x,1)

theorem live_bm (e : R.Entries i) (k : ℕ) : BM (R.Live e k) :=
  (R.log e k).bm_recurs.pull (measurable_id.prodMk measurable_const)

theorem live_inv (e : R.Entries i) (k : ℕ) : D.Inv (R.Live e k) := by
  rintro x y ⟨g,hg⟩ hx
  obtain ⟨b,hb⟩ := hg.cost
  intro m l a
  obtain ⟨d,hd,h⟩ := hx (m+1) (l+1) (a+b+m+C.L.len (π g))
  refine ⟨d+1,by omega,?_⟩
  intro t ht ht' v hv
  change C.L.len v ≤ m*t^2 at hv
  have hfull := h t (by omega) (by omega)
  have hprev := h (t-1) (by omega) (by omega)
  have hl : C.L.len (π g) ≤ t^2 :=
    le_trans (by omega : C.L.len (π g) ≤ t) (Nat.le_self_pow (by decide) t)
  have hvg : C.L.len (v*π g) ≤ (m+1)*t^2 := by
    rw [add_mul,one_mul]
    exact (C.L.len_mul _ _).trans (Nat.add_le_add hv hl)
  have ha := (hfull (v*π g) hvg)
  have hh : (m+1)*t^2 ≤ width (t-1) := by
    unfold width
    rw [Nat.sub_add_cancel (show 1 ≤ t by omega)]
    exact (Nat.mul_le_mul_right _ (by omega : m+1 ≤ t)).trans
      (by rw [show t*t^2 = t^3 by ring]; exact Nat.le_mul_of_pos_left _ (by decide))
  have he := R.align e (hb.mono (by omega : b ≤ t-1)) (by omega : t-1 < t)
    (Or.inl (R.activity e hprev.center))
    ((C.mem v _).mpr ((by rw [add_mul,one_mul]; omega : C.L.len v ≤ (m+1)*t^2).trans hh))
    ((C.mem _ _).mpr (hvg.trans hh)) 0
  rw [at_root] at ha ⊢
  exact he.symm.trans ha

def fullGroup (i : Bool) (k s : ℕ) (x : X) :=
  ∃ p, chunk k s p ∧ (R.day p).E.Full p i x

theorem live_of_groups (e : R.Entries i)
    (h : ∀ l a : ℕ, ∃ b ≥ a, ∀ s, b < s → s ≤ b+l → R.fullGroup i k s x) :
    R.Live e k x := by
  intro m l a
  obtain ⟨b,hb,h⟩ := h l (a+m)
  refine ⟨b,by omega,?_⟩
  intro s hs ht u hu
  obtain ⟨p,hp,hf⟩ := h s hs ht
  change C.L.len u ≤ m*s^2 at hu
  rw [at_root]
  apply (R.lit_iff e).mpr
  exact ⟨p,hp,hf u (C.up (chunk_gt hp).le ((C.mem _ _).mpr (hu.trans (wide (by omega)))))⟩

theorem contains_chunk (k l a n : ℕ) (hk : 0 < k)
    (hn : k*a + k*(l+2) ≤ n) :
    ∃ b ≥ a, ∀ s, b < s → s ≤ b+l → ∀ p, chunk k s p → p ∈ dates n := by
  let b := n^2/k+1
  have h₁ : k*b ≤ n^2 + k := by
    unfold b
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h₂ : n^2 < k*b := by
    unfold b
    rw [mul_add,mul_one]
    have h := Nat.mod_add_div (n^2) k
    have ht := Nat.mod_lt (n^2) hk
    omega
  have hn' : n ≤ n^2 := Nat.le_self_pow (by decide) _
  refine ⟨b,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_left (by omega : k*a ≤ k*b) hk
  intro s hs ht p hp
  rw [date_in]
  refine ⟨lt_trans h₂ ((Nat.mul_le_mul_left k hs.le).trans_lt hp.1),?_⟩
  have he : k*(s+1) ≤ k*(b+l+1) := Nat.mul_le_mul_left _ (by omega)
  have h₃ := hp.2.trans he
  rw [mul_add,mul_one,mul_add] at h₃
  rw [mul_add,mul_two] at hn
  rw [show (n+1)^2 = n^2 + n + n + 1 by ring]
  omega

theorem live_cover (e : ∀ i, R.Entries i) (hx : R.Rich x) :
    ∃ i k, R.Live (e i) k x := by
  by_cases h : ∀ l : ℕ, ∃ a, ∀ p, a < p → p ≤ a+l → (R.day p).E.Full p false x
  · refine ⟨false,1,R.live_of_groups _ ?_⟩
    intro l a
    obtain ⟨b,hb⟩ := h (a+l+1)
    refine ⟨b+a,by omega,?_⟩
    intro s hs ht
    exact ⟨s+1,by simp [chunk],hb _ (by omega) (by omega)⟩
  · push Not at h
    obtain ⟨k,hk⟩ := h
    have hk' : 0 < k := by obtain ⟨_,h₁,h₂,_⟩ := hk 0; omega
    refine ⟨true,k,R.live_of_groups _ ?_⟩
    intro l a
    obtain ⟨n,hn,h⟩ := hx (k*a+k*(l+2))
    obtain ⟨b,hb,hw⟩ := contains_chunk k l a n hk' hn
    refine ⟨b,hb,?_⟩
    intro s hs ht
    obtain ⟨p,hp,hp',hf⟩ := hk (k*s)
    have hc : chunk k s p := ⟨hp,by rwa [mul_add,mul_one]⟩
    obtain ⟨i,hi⟩ := h p (hw s hs ht p hc)
    cases i with
    | false => exact (hf hi).elim
    | true => exact ⟨p,hc,hi⟩

end Run

end Parallel
end SolvableHyperfinite
