import SolvableProof.Transport
import SolvableProof.Strip
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open MetabelianHyperfinite.PaletteScale

variable {G : Type*} [Group G]

def disk (L : ProperIntegerLength G) (r : ℕ) : Finset G := (L.finite_ball r).toFinset

@[simp] theorem mem_disk (L : ProperIntegerLength G) (r : ℕ) (g : G) :
    g ∈ disk L r ↔ L.len g ≤ r := Set.Finite.mem_toFinset _

theorem disk_card (L : ProperIntegerLength G) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ r : ℕ, (disk L r).card ≤ K ^ (r+1) := by
  obtain ⟨K,hK,h⟩ := L.exponential_ball
  refine ⟨K,hK,fun r => ?_⟩
  have hsub : (disk L r : Set G) ⊆ {g : G | L.len g ≤ r} := fun _ hg => (mem_disk _ _ _).mp hg
  have hle := (Set.encard_mono hsub).trans (h r)
  have hcast : ((disk L r).card : ℕ∞) ≤ (K : ℕ∞) ^ (r+1) := by simpa using hle
  exact_mod_cast hcast

theorem disk_grows (L : ProperIntegerLength G) {r t : ℕ} (h : r ≤ t) :
    disk L r ⊆ disk L t :=
  fun _ hv => (mem_disk _ _ _).mpr (((mem_disk _ _ _).mp hv).trans h)

theorem length_pow (L : ProperIntegerLength G) (s : G) (n : ℕ) :
    L.len (s^n) ≤ n*L.len s := by
  induction n with
  | zero => simp [L.len_one]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (L.len_mul _ _).trans (Nat.add_le_add_right ih _)

theorem length_zpow (L : ProperIntegerLength G) (s : G) (n : ℤ) :
    L.len (s^n) ≤ n.natAbs*L.len s := by
  cases n with
  | ofNat n => simpa using length_pow L s n
  | negSucc n => simpa [zpow_negSucc,L.len_inv] using length_pow L s (n+1)

theorem encode_size {K h b : ℕ} (hb : b ≤ K^(h^2+1)) :
    (2^(h+1))^b ≤ tripleExp (K+1+2*h) := by
  have hk : K ≤ 2^K := K.lt_two_pow_self.le
  have hc : b ≤ 2^(K*(h^2+1)) := by
    rw [pow_mul]
    exact hb.trans (Nat.pow_le_pow_left hk _)
  have hd : h+1 ≤ 2^h := h.lt_two_pow_self
  have he : h+K*(h^2+1) ≤ 2^(K+1+2*h) := by
    calc
      _ ≤ (K+1)*(h+1)^2 := by nlinarith
      _ ≤ 2^(K+1)*(2^h)^2 := Nat.mul_le_mul (K+1).lt_two_pow_self.le (Nat.pow_le_pow_left hd _)
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mul_comm h 2]
  unfold tripleExp
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^h * 2^(K*(h^2+1)) := Nat.mul_le_mul hd hc
    _ = 2^(h+K*(h^2+1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

def region (L : ProperIntegerLength G) (N h : ℕ) := disk L (h^2/(8*N))
theorem mem_region {L : ProperIntegerLength G} {N h : ℕ} {v : G} (hn : 1 ≤ N) :
    v ∈ region L N h ↔ 8*N*L.len v ≤ h^2 := by
  rw [region,mem_disk,Nat.le_div_iff_mul_le (by omega),mul_comm (L.len v)]

def width (L : ProperIntegerLength G) (N h : ℕ) :=
  if h = 0 then 1 else (2^(h+1))^(region L N h).card

theorem width_linear (L : ProperIntegerLength G) : ∃ C : ℕ, ∀ N h,
    Strip.radius (width L N h) ≤ C+4*h := by
  obtain ⟨K,hK,hb⟩ := disk_card L
  refine ⟨2*(K+1)+13,fun N h => ?_⟩
  by_cases hh : h = 0
  · simp [width,hh,Strip.radius]
  rw [width, if_neg hh]
  have hr : (region L N h).card ≤ K^(h^2+1) :=
    (hb _).trans (Nat.pow_le_pow_right hK (Nat.add_le_add_right (Nat.div_le_self _ _) _))
  exact (Strip.radius_le (encode_size hr)).trans (by omega)

end SolvableHyperfinite
