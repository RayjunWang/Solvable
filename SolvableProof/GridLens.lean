import SolvableProof.GridTrap
import SolvableProof.GridCenters
import SolvableProof.Packing

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]

abbrev Axis (D : Subgroup G) := Fin (abelianRank D)
abbrev Parity (D : Subgroup G) := Axis D → Fin 2
def parity {I : Type*} (c : Coord I) : I → Fin 2 := fun i =>
  ⟨(c i % 2).toNat,by have := Int.emod_lt_of_pos (c i) (by decide : (0 : ℤ) < 2); omega⟩

theorem parity_eq {I : Type*} {c c' : Coord I} (h : parity c = parity c') : SameParity c c' := by
  intro i
  have he : (c i % 2).toNat = (c' i % 2).toNat := congrArg Fin.val (congrFun h i)
  have h₁ := Int.emod_nonneg (c i) (by decide : (2 : ℤ) ≠ 0)
  have h₂ := Int.emod_nonneg (c' i) (by decide : (2 : ℤ) ≠ 0)
  omega

/-- Horizontal steps viewed from each of the finitely many translates. -/
structure Bridge (B : Alphabet D) (S : Finset G) (C : Alphabet H) where
  one : 1 ∈ S
  e : S → D →* H
  conj : ∀ s d, (e s d).val = s.val * d.val * s.val⁻¹
  letters : ∀ s d, d ∈ B.letters → e s d ∈ C.letters

variable {B : Alphabet D} {S : Finset G} {C : Alphabet H}

namespace Bridge
variable (E : Bridge B S C)

def base : S := ⟨1,E.one⟩

theorem word (s : S) {r : ℕ} {d : D} (hd : B.W r d) : C.W r (E.e s d) :=
  word_map (E.e s) (E.letters s) hd

theorem act (s : S) (d : D) (x : X) :
    (E.e s d).val • (s.val • x) = s.val • (d • x) := by
  rw [E.conj,mul_smul,inv_smul_smul,mul_smul]
  rfl

@[simp] theorem base_val : E.base.val = 1 := rfl

@[simp] theorem base_act (d : D) (x : X) :
    (E.e E.base d).val • x = d • x := by simpa using E.act E.base d x

end Bridge

def Compatible (E : Bridge B S C) (K : Subgroup H) (P : Subgroup D) (s : S) :=
  P ≤ K.comap (E.e s) ∧ spanQ (K.comap (E.e s)) ≤ spanQ P

/-- Numerical choices at one time. k counts the possible positions of a
path through the old exclusion set. The construction uses no radius N yet. -/
structure Lens (E : Bridge B S C) (K : Subgroup H) (t b : ℕ) where
  φ : H →* MCoord (Axis D)
  kill : ∀ h ∈ K, φ h = 1
  margin : ℕ
  gap : ℕ
  side : ℕ
  width : 2*margin + gap < side
  small : ∀ h, C.W (B.count b + 2) h → ∀ i, |(φ h).toAdd i| ≤ (margin : ℤ)
  medium : ∀ h, C.W (1+b+1+1) h → ∀ i, |(φ h).toAdd i| ≤ (gap : ℤ)
  bound : ℕ
  back : ∀ s P, P ∈ B.possibilities t → Compatible E K P s →
    ∀ d, (∀ i, |(φ (E.e s d)).toAdd i| ≤ ((side+2*margin : ℕ) : ℤ)) →
    ∃ a, B.W bound a ∧ proj P a = proj P d

theorem bound_coord {I : Type*} [Fintype I] (C : Alphabet H)
    (φ : H →* MCoord I) (r : ℕ) :
    ∃ m : ℕ, ∀ h, C.W r h → ∀ i, |(φ h).toAdd i| ≤ (m : ℤ) := by
  let f := fun z : H × I => ((φ z.1).toAdd z.2).natAbs
  refine ⟨((C.F r) ×ˢ Finset.univ).sup f,fun h hh i => ?_⟩
  have ht := Finset.le_sup (f := f) (show (h,i) ∈ (C.F r) ×ˢ Finset.univ from
    Finset.mem_product.mpr ⟨C.mem.mpr hh,Finset.mem_univ i⟩)
  rw [← Int.natCast_natAbs]
  exact_mod_cast ht

theorem have_lens [Group.FG D] [Group.FG H] (E : Bridge B S C) (K : Subgroup H) (t b : ℕ) :
    Nonempty (Lens E K t b) := by
  obtain ⟨φ,hk,ht⟩ := exists_multiplicative_coordinates E.e K
  obtain ⟨m,hm⟩ := bound_coord C φ (B.count b + 2)
  obtain ⟨g,hg⟩ := bound_coord C φ (1+b+1+1)
  let p := 2*m+g+1
  let I := ↥S × ↥(B.possibilities t)
  let ok (i : I) (n : ℕ) := Compatible E K i.2.val i.1 → ∀ d,
    (∀ j, |(φ (E.e i.1 d)).toAdd j| ≤ ((p+2*m : ℕ) : ℤ)) →
      ∃ a, B.W n a ∧ proj i.2.val a = proj i.2.val d
  have hi (i : I) : ∃ n, ∀ l ≥ n, ok i l := by
    by_cases h : Compatible E K i.2.val i.1
    · let P := i.2.val
      let s := i.1
      have hKill (d : D) (hd : d ∈ P) : φ (E.e s d) = 1 := hk _ (h.1 hd)
      have hTor (d : D) (hd : φ (E.e s d) = 1) : ∃ n : ℕ, 0 < n ∧ d^n ∈ P := by
        obtain ⟨r,hr,hr'⟩ := ht s d hd
        obtain ⟨a,ha,ha'⟩ := spanQ_le.mp h.2 (d^r) (show E.e s (d^r) ∈ K by rwa [map_pow])
        exact ⟨r*a,Nat.mul_pos hr ha,by rwa [pow_mul]⟩
      obtain ⟨n,hn⟩ := inverse_bound B.inv B.gen (φ.comp (E.e s)) P hKill hTor (p+2*m)
      refine ⟨n,fun l hl _ d hd => ?_⟩
      obtain ⟨a,ha,ha'⟩ := hn d hd
      refine ⟨a,B.mono hl ha,?_⟩
      have hx : proj P (d/a) = 1 := (QuotientGroup.eq_one_iff _).mpr ha'
      rw [map_div,div_eq_one] at hx
      exact hx.symm
    · exact ⟨0,fun _ _ he => (h he).elim⟩
  obtain ⟨n,hn⟩ := uniformize _ hi
  exact ⟨⟨φ,hk,m,g,p,Nat.lt_succ_self _,hm,hg,n,fun s P hP =>
    hn (s,⟨P,hP⟩) n le_rfl⟩⟩

namespace Lens
variable {E : Bridge B S C} {K : Subgroup H} {t b : ℕ} (L : Lens E K t b)

abbrev ψ (s : S) : D →* MCoord (Axis D) := L.φ.comp (E.e s)
def next := max b (S.card * (L.bound + (1+b+1)) + 2 * (1+b))
def need := 2 * (L.next + (1+b+1)) + L.bound + B.count b + 6

theorem plus_bound {P : Subgroup D} (hP : P ∈ B.possibilities t)
    (h : Compatible E K P E.base)
    {z : H} {c : Coord (Axis D)} (hc : InCube L.side 0 c (L.φ z).toAdd)
    {A : X → Prop} {x : X} (g : D)
    (hp : Plus B A (B.count b) L.side (L.ψ E.base) c
      (((L.ψ E.base) g).toAdd + (L.φ z).toAdd) (g • x)) :
    ∃ e, B.W L.bound e ∧ proj P e = proj P g := by
  have hsmall (d : D) (hd : B.W (B.count b+2) d) := L.small _ (E.word E.base hd)
  obtain ⟨d,hd,he⟩ := hp.near
  have hi := cube_extend (ψ := L.ψ E.base) (B := B) (k := B.count b)
    ⟨d,B.mono (by omega) hd,he⟩ hsmall
  have hh : InCube L.side L.margin c (L.φ z).toAdd := by
    intro i
    have hl := hc i
    omega
  have hf := close_of_sameCube hi hh
  apply L.back E.base _ hP h g
  intro i
  simpa only [Pi.add_apply,add_sub_cancel_right,ψ,MonoidHom.comp_apply] using hf i

end Lens
end SolvableHyperfinite.Grid
