import SolvableProof.Records

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log

variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}

theorem base_ball (hu : N ≤ h) (hv : D.L.len v ≤ N) : N*D.L.len v ≤ h^2 := by
  rw [sq]
  exact Nat.mul_le_mul hu (hv.trans hu)

theorem Pass.open_later (hp : D.Pass N x y) (hr : D.Reach N x h)
    (hb : D.Block x t M N) (hm : N ≤ M) (ht : h+N ≤ t) :
    D.Opening N y t := by
  have hl := hr.min
  refine ⟨by omega,?_⟩
  intro s hs hu v hv
  exact ((hp _ hr _ (by omega : h < s)).onAt (base_ball (by omega) hv)).mp
    (hb s (by omega) hu v hv)

theorem Reach.cross (hr : D.Reach M x h) (hp : D.Pass N x y) (hm : 2*N ≤ M) :
    D.Reach N y h := by
  induction hr with
  | @start t ho =>
    have ht := ho.1
    have h₁ : D.Opening N x (t-N) :=
      ⟨by omega, ho.2.part (by omega) (by omega) (by omega)⟩
    exact .start (hp.open_later (.start h₁) (ho.2.part (by omega) le_rfl (by omega)
      : D.Block x t M N) (by omega) (by omega))
  | renew hr ht ha ih =>
    have he := hp _ (hr.smaller (by omega)) _ ht
    exact .renew ih ht (he.hit (ha.mono (by omega) le_rfl))

theorem Pass.comp (hp : D.Pass N x y) (hq : D.Pass N y z) (hm : 2*N ≤ M) :
    D.Pass M x z := by
  intro h hr t ht
  exact ((hp _ (hr.smaller (by omega)) _ ht).trans (hq _ (hr.cross hp hm) _ ht)).weaken
    (by omega) le_rfl

theorem P.comp (hp : D.P N x y) (hq : D.P N y z) : D.P (2*N) x z :=
  ⟨hp.1.comp hq.1 le_rfl, hq.2.comp hp.2 le_rfl⟩

theorem P.chain (hp : D.P N x y) (hq : D.P M y z) : D.P (2*max N M) x z :=
  (hp.larger (le_max_left _ _)).comp (hq.larger (le_max_right _ _))

theorem shifted_ball {a b : ℕ} (hh : 2*M ≤ h) (hM : 2*N+b ≤ M) (ha : M*a ≤ h^2) :
    N*(a+b) ≤ h^2 := by
  rcases le_total a b with hab|hab
  · rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  · calc
      _ ≤ N*(a+a) := Nat.mul_le_mul_left N (by omega)
      _ = 2*N*a := by ring
      _ ≤ M*a := Nat.mul_le_mul_right a (by omega)
      _ ≤ h^2 := ha

theorem Reach.pull (hr : D.Reach M (g • x) h) (hm : 2*N+D.L.len g ≤ M) :
    D.Reach N x h := by
  induction hr with
  | @start t ho =>
    have hb := ho.2.translate (g := g⁻¹) (h := N) (by rw [D.L.len_inv]; omega)
    rw [inv_smul_smul] at hb
    exact .start ⟨by have := ho.1; omega,hb.part le_rfl le_rfl (by omega)⟩
  | @renew h t hr ht hh ih =>
    obtain ⟨v,hv,hb⟩ := hh
    rw [smul_smul] at hb
    exact .renew ih ht ⟨v*g,(Nat.mul_le_mul_left _ (D.L.len_mul _ _)).trans
      (shifted_ball hr.min hm hv),hb⟩

theorem Pass.shift (hp : D.Pass N x y) (hm : 2*N+D.L.len g ≤ M) :
    D.Pass M (g • x) (g • y) := by
  intro h hr t ht v hv j hj
  simp only [smul_smul]
  exact hp h (hr.pull hm) t ht (v*g)
    ((Nat.mul_le_mul_left _ (D.L.len_mul _ _)).trans (shifted_ball hr.min hm hv)) j hj

theorem P.shift (hp : D.P N x y) (g : G) :
    D.P (2*N+D.L.len g) (g • x) (g • y) :=
  ⟨hp.1.shift le_rfl,hp.2.shift le_rfl⟩

theorem P.tail (hp : D.P N x y) : D.Tail x y :=
  ⟨N+1,by omega,hp.larger (by omega)⟩

theorem Tail.refl (D : Log G X) (x : X) : D.Tail x x := (P.refl D 0 x).tail

theorem Tail.symm (hp : D.Tail x y) : D.Tail y x := by
  obtain ⟨_,_,hm⟩ := hp
  exact hm.symm.tail

theorem Tail.trans (hp : D.Tail x y) (hq : D.Tail y z) : D.Tail x z := by
  obtain ⟨_,_,hm⟩ := hp
  obtain ⟨_,_,hn⟩ := hq
  exact (hm.chain hn).tail

theorem Tail.shift (hp : D.Tail x y) (g : G) : D.Tail (g • x) (g • y) := by
  obtain ⟨_,_,hm⟩ := hp
  exact (hm.shift g).tail

theorem Recurs.shift (hr : D.Recurs x) (g : G) : D.Recurs (g • x) := by
  intro C l a
  obtain ⟨b,hb,h⟩ := hr (C+1) l (a+D.L.len g)
  refine ⟨b,by omega,?_⟩
  intro t ht hu
  exact (h _ ht hu).translate (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) t])

theorem Recurs.full_late (hr : D.Recurs x) (R l a : ℕ) :
    ∃ b ≥ a, ∀ t, b < t → t ≤ b+l → D.Full x t R := by
  obtain ⟨b,hb,h⟩ := hr R l (a+1)
  refine ⟨b,by omega,?_⟩
  intro t ht hu
  apply (h _ ht hu).smaller
  exact Nat.le_mul_of_pos_right R (Nat.pow_pos (by omega))

end Log
end SolvableHyperfinite
