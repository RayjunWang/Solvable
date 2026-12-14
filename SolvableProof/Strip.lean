import SolvableProof.Words
import MetabelianProof.PaletteCompression
import MetabelianProof.PaletteScale

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Strip
open scoped Classical

open LocalHirschHyperfinite.FiniteNeighborColoring
variable {p m R n : ℕ}


abbrev Line (m : ℕ) := ℤ → Fin m

/-- A translation-invariant one-sided code on words. -/
structure Code (m R : ℕ) where
  f : Line m → Line 16
  keep : ∀ q r, q r ≠ q (r+1) → f q r ≠ f q (r+1)
  agree : ∀ q q' r r', (∀ n : ℕ, n ≤ R → q (r+n) = q' (r'+n)) → f q r = f q' r'

def simple (h : m ≤ 16) (R : ℕ) : Code m R where
  f q r := Fin.castLE h (q r)
  keep _ _ hn he := hn (Fin.ext (congrArg (@Fin.val 16) he))
  agree _ _ _ _ he := congrArg (Fin.castLE h) (by simpa using he 0 (Nat.zero_le _))

def round (q : Line m) : Line (bitPalette 1 m) :=
  bitCompress (fun (_ : Fin 1) r => r+1) q

theorem round_ne {q : Line m} {r : ℤ} (hn : q r ≠ q (r+1)) :
    round q r ≠ round q (r+1) := by
  intro h
  have he := congrFun ((tupleCode 1 m).injective h) 0
  have hi : bitPosition (q r) (q (r+1)) = bitPosition (q (r+1)) (q (r+1+1)) :=
    congrArg Prod.fst he
  have hv : (q r).val.testBit (bitPosition (q r) (q (r+1))).val =
      (q (r+1)).val.testBit (bitPosition (q (r+1)) (q (r+1+1))).val :=
    congrArg Prod.snd he
  rw [← hi] at hv
  exact bitPosition_works hn hv

def add (C : Code (bitPalette 1 m) R) : Code m (R+1) where
  f q := C.f (round q)
  keep _ r hn := C.keep _ r (round_ne hn)
  agree q q' r r' he := by
    apply C.agree
    intro n hn
    have h₀ := he n (by omega)
    have h₁ : q (r+n+1) = q' (r'+n+1) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using he (n+1) (by omega)
    unfold round bitCompress
    simp only [h₀,h₁]

theorem poly (hn : 4 ≤ n) : 2*n+4 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem shrink (h : 16 < m) : bitPalette 1 m < m := by
  simp only [bitPalette,pow_one,binaryWidth]
  have ha : 4 < Nat.clog 2 m := by
    by_contra! hle
    have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hle
    norm_num at this
    omega
  have hb : 2^(Nat.clog 2 m-1) < m := by
    by_contra! hle
    have := Nat.clog_le_of_le_pow hle
    omega
  have := poly (n := Nat.clog 2 m-1) (by omega)
  omega

theorem any_code (h : m ≤ R) : Nonempty (Code m R) := by
  induction R generalizing m with
  | zero => exact ⟨simple (by omega) _⟩
  | succ R ih =>
    by_cases hm : m ≤ 16
    · exact ⟨simple hm _⟩
    have hs := shrink (not_le.mp hm)
    obtain ⟨C⟩ := ih (m := bitPalette 1 m) (by omega)
    exact ⟨add C⟩

def radius (m : ℕ) := if m ≤ 16 then 0 else compressedRadius 1 m

def code (m : ℕ) : Code m (radius m) := by
  unfold radius
  split
  · exact simple (by assumption) 0
  · exact add (add (add (Classical.choice (any_code le_rfl))))

theorem Code.measurable (C : Code m R) {X : Type*} [MeasurableSpace X] {q : X → Line m}
    (hq : ∀ r, Measurable (fun x => q x r)) (r : ℤ) :
    Measurable (fun x => C.f (q x) r) := by
  let v : X → Fin (R+1) → Fin m := fun x i => q x (r+i.val)
  have hv : Measurable v := measurable_pi_lambda _ (fun _ => hq _)
  apply measurable_by_fibers
  intro b
  let B := {a | ∃ x, v x = a ∧ C.f (q x) r = b}
  apply (BM.test hv (fun a => a ∈ B)).of_iff
  intro x
  constructor
  · rintro ⟨y,hy,he⟩
    rw [← he]
    apply C.agree
    intro n hn
    exact congrFun hy.symm ⟨n,by omega⟩
  · exact fun he => ⟨x,rfl,he⟩

theorem round_size (h : m ≤ 2^n) : bitPalette 1 m ≤ 2*(n+1) := by
  simp only [bitPalette,pow_one,binaryWidth]
  have := Nat.clog_le_of_le_pow h
  omega

theorem twice_shift (n : ℕ) : 2*(2^n+1) ≤ 2^(n+2) := by
  have : 0 < 2^n := by positivity
  rw [pow_add]
  norm_num
  omega

theorem radius_le (h : m ≤ MetabelianHyperfinite.PaletteScale.tripleExp n) : radius m ≤ 2*n+13 := by
  have ha : bitPalette 1 m ≤ 2^(2^n+2) := (round_size h).trans (twice_shift _)
  have hb : bitPalette 1 (bitPalette 1 m) ≤ 2^(n+3) := by
    apply le_trans (round_size ha)
    rw [pow_add]
    have : 0 < 2^n := by positivity
    norm_num
    omega
  have hc := round_size hb
  unfold radius compressedRadius
  split <;> omega

end SolvableHyperfinite.Strip
