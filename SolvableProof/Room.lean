import SolvableProof.ReadTail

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
variable {K : Key}

/-- The raw comparison has room for the initial block and the extra
positions used in the color reduction. -/
def Room (D : Log G X) (K : Key) (a s : G) :=
  ∀ v, K.n ≤ v → ∀ r : ℤ,
    |r| ≤ 10*((v:ℤ)+1) + (Strip.radius (width D.L K.N v) : ℤ) →
    2*K.N*(K.R + D.L.len (s^r*a)) ≤ v^2

theorem room_eventually (D : Log G X) (a s : G) (N R : ℕ) :
    ∃ n, ∀ K : Key, K.N = N → K.R = R → n ≤ K.n → D.Room K a s := by
  obtain ⟨C,hC⟩ := width_linear D.L
  let B := R + (C+24)*D.L.len s + D.L.len a
  refine ⟨2*N*B+1,?_⟩
  intro K hN hR hn v hv r hr
  rw [hN,hR]
  have h1 : 1 ≤ v := by omega
  have h₂ : r.natAbs ≤ (C+24)*v := by
    have := hC K.N v
    rw [abs_le] at hr
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right C h1
    omega
  have h₃ : R+D.L.len (s^r*a) ≤ B*v := by
    have ha := D.L.len_mul (s^r) a
    have hb := (length_zpow D.L s r).trans (Nat.mul_le_mul_right (D.L.len s) h₂)
    have hc := Nat.le_mul_of_pos_right R h1
    have hd := Nat.le_mul_of_pos_right (D.L.len a) h1
    unfold B
    rw [add_mul,add_mul,mul_assoc (C+24),Nat.mul_comm (D.L.len s) v,
      ← mul_assoc (C+24)]
    omega
  exact (Nat.mul_le_mul_left (2*N) h₃).trans
    (by rw [← mul_assoc,sq]; exact Nat.mul_le_mul_right _ (by omega))

variable {a s : G} {r : ℤ}

theorem Room.raw (hm : D.Room K a s) (hu : K.n ≤ u) (hh : h ≤ u)
    (hr : |r| ≤ 10*((u:ℤ)+1)+(Strip.radius (width D.L K.N u):ℤ))
    (hv : 8*K.N*D.L.len v ≤ h^2) :
    K.N*D.L.len (v*(s^r*a)) ≤ u^2 := by
  apply le_trans (Nat.mul_le_mul_left _ (D.L.len_mul _ _))
  have h₁ := hm u hu r hr
  have h₂ := hv.trans (Nat.pow_le_pow_left hh 2)
  rw [mul_add]
  rw [mul_add, mul_assoc 2, mul_assoc 2] at h₁
  rw [mul_assoc 8] at h₂
  omega

theorem Room.init (hm : D.Room K a s) (hu : K.n ≤ u) (hr : |r| ≤ 10*((u:ℤ)+1))
    (hv : D.L.len v ≤ K.R) :
    K.N*D.L.len (v*(s^r*a)) ≤ u^2 := by
  have ha := hm u hu r (by omega)
  exact le_trans (Nat.mul_le_mul (show K.N ≤ 2*K.N by omega)
    ((D.L.len_mul _ _).trans (Nat.add_le_add_right hv _))) ha

theorem Room.agree (hm : D.Room K a s) (hu : K.n ≤ u) (hh : h ≤ u)
    (hr : |r| ≤ 10*((u:ℤ)+1)+(Strip.radius (width D.L K.N u):ℤ))
    (ha : D.Agree K.N x y u t) :
    D.Agree (8*K.N) (s^r • a • x) (s^r • a • y) h t := by
  intro v hv j hj
  rw [smul_smul (s^r),smul_smul (s^r),smul_smul,smul_smul]
  exact ha _ (hm.raw hu hh hr hv) _ (hj.trans hh)

theorem Room.update (hm : D.Room K a s) (hu : K.n ≤ u) (hh : h ≤ u)
    (hr : |r| ≤ 10*((u:ℤ)+1)) (ha : D.Ask K (s^r • a • x) h t) :
    D.Hit K.N x u t := by
  obtain ⟨v,hv,hb⟩ := ha.hit
  rw [smul_smul (s^r),smul_smul] at hb
  exact ⟨_,hm.raw hu hh (r := r) (by omega) hv,hb⟩

theorem Room.initial (hm : D.Room K a s) (hu : K.n ≤ u) (hr : |r| ≤ 10*((u:ℤ)+1))
    (hp : D.P K.N x y) (hx : D.Reach K.N x u) (hd : K.l ∣ u) (ht : u < t) :
    D.Initial K (s^r • a • x) t ↔ D.Initial K (s^r • a • y) t := by
  apply and_congr_right
  intro h
  have hb := spacing ht hd h.2.1
  unfold Block Full
  apply forall_congr'
  intro w
  apply imp_congr_right
  intro hw
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro hv
  rw [smul_smul (s^r),smul_smul (s^r),smul_smul,smul_smul]
  exact (hp.1 _ hx w (by omega)).onAt (hm.init hu hr hv)

end Log
end SolvableHyperfinite
