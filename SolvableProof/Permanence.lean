import SolvableProof.Grouping

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

/-- Left multiplication on addresses. The roots of the records are fixed. -/
scoped instance addressAction {X J : Type*} [Group J] : MulAction J (X × J) where
  smul g z := (z.1,g*z.2)
  one_smul z := Prod.ext rfl (one_mul _)
  mul_smul g h z := Prod.ext rfl (mul_assoc _ _ _)

scoped instance measurableAction {X J : Type*} [Group J] [MeasurableSpace X]
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] :
    MeasurableConstSMul J (X × J) :=
  ⟨fun g => measurable_fst.prodMk (count_map measurable_snd (fun v : J => g*v))⟩

theorem at_root (x : X) (u : J) : u • (x,(1 : J)) = (x,u) := Prod.ext rfl (mul_one _)

theorem wide (h : m ≤ n) : m*n^2 ≤ width n := by
  calc
    m*n^2 ≤ (n+1)*(n+1)^2 := by gcongr <;> omega
    _ = (n+1)^3 := by ring
    _ ≤ width n := Nat.le_mul_of_pos_left _ (by decide : 0 < 10)

theorem reach_room {a b h : ℕ} (hb : b ≤ h) (ha : a ≤ h^2) : a+b ≤ width h := by
  have h1 : h ≤ h^2 := Nat.le_self_pow (by decide) _
  have h2 : h^2 ≤ (h+1)^3 := by
    apply le_trans (Nat.pow_le_pow_left (Nat.le_succ h) 2)
    apply Nat.pow_le_pow_right <;> omega
  unfold width
  omega

namespace Run

variable (R : Run C) (e : R.Entries i)

def active (i : Bool) (k h : ℕ) (x : X) := ∃ u, R.lit i k h (x,u)

theorem activity {h : ℕ} (he : (R.log e k).onAt α h) : R.active i k h α.1 :=
  ⟨α.2,(R.lit_iff e).mp he⟩

theorem align {h : ℕ} (hd : D.J h x g y) (ht : h < t)
    (ha : R.active i k h x ∨ R.active i k h y)
    (hu : u ∈ C.addr h) (hv : u*π g ∈ C.addr h) (j : ℕ) :
    (R.log e k).bit (x,u*π g) t j = (R.log e k).bit (y,u) t j := by
  have hx : ∃ p, chunk k h p ∧
      ((∃ w, R.bit i p (x,w)) ∨ (∃ w, R.bit i p (y,w))) := by
    rcases ha with ⟨w,p,hp,hw⟩|⟨w,p,hp,hw⟩
    · exact ⟨p,hp,Or.inl ⟨w,hw⟩⟩
    · exact ⟨p,hp,Or.inr ⟨w,hw⟩⟩
  obtain ⟨p,hp,hb⟩ := hx
  have hl := chunk_gt hp
  have hw := R.lifted (Nat.zero_lt_of_lt hl) (hd.mono hl.le)
    (C.up hl.le hu) (C.up hl.le hv) hb
  exact R.permanent e hw (hp.2.trans (Nat.mul_le_mul_left _ ht)) j

theorem scans {N h : ℕ} (hN : 1 ≤ N) (hd : D.J N x g y) (hl : C.L.len (π g) ≤ N)
    (hh : 2*N ≤ h) (ht : h < t) (ha : R.active i k h x ∨ R.active i k h y) :
    (R.log e k).Agree N (x,π g) (y,1) h t := by
  intro u hu j _
  change N * C.L.len u ≤ h^2 at hu
  have hw := (Nat.le_mul_of_pos_left _ hN).trans hu
  have hm := reach_room (a := C.L.len u) (b := C.L.len (π g)) (h := h) (by omega) hw
  rw [at_root]
  exact R.align e (hd.mono (by omega : N ≤ h)) ht ha
    ((C.mem _ _).mpr (by omega)) ((C.mem _ _).mpr ((C.L.len_mul _ _).trans hm)) _

theorem forward (k : ℕ) (hd : D.Goes x g y) :
    (R.log e k).Tail (y,1) (π g • (x,1)) := by
  rw [at_root]
  obtain ⟨b,hb⟩ := hd.cost
  let N := b+C.L.len (π g)+1
  have hn : 1 ≤ N := by unfold N; omega
  have hl : C.L.len (π g) ≤ N := by unfold N; omega
  have h := hb.mono (by unfold N; omega : b ≤ N)
  refine ⟨N,hn,?_,?_⟩
  · intro t hr s hs
    obtain ⟨u,hu⟩ := hr.active hn
    exact (R.scans e hn h hl hr.min hs (Or.inr (R.activity e hu))).symm
  · intro t hr s hs
    obtain ⟨u,hu⟩ := hr.active hn
    exact R.scans e hn h hl hr.min hs (Or.inl (R.activity e hu))

end Run

end Parallel
end SolvableHyperfinite
