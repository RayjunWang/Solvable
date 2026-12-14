import SolvableProof.Part

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

/-- Reflexive symmetric Borel tests in one ambient equivalence. -/
structure Test (A : Ambient X) where
  rel : PairRel X
  br : BR rel
  ambient : ∀ ⦃x y⦄, rel x y → A.link x y
  self : ∀ x, rel x x
  rev : ∀ ⦃x y⦄, rel x y → rel y x

namespace Test

instance : CoeFun (Test A) (fun _ => X → X → Prop) := ⟨Test.rel⟩

instance : Preorder (Test A) where
  le R S := ∀ ⦃x y⦄, R x y → S x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h k _ _ e := k (h e)

variable {R S T : Test A}

def sum (R S : Test A) : Test A where
  rel x y := R x y ∨ S x y
  br := R.br.either S.br
  ambient _ _ h := h.elim (fun e => R.ambient e) (fun e => S.ambient e)
  self _ := Or.inl (R.self _)
  rev _ _ h := h.imp (fun e => R.rev e) (fun e => S.rev e)

theorem left (R S : Test A) : R ≤ R.sum S := fun _ _ h => Or.inl h
theorem right (R S : Test A) : S ≤ R.sum S := fun _ _ h => Or.inr h

theorem sum_le (h : R ≤ T) (k : S ≤ T) : R.sum S ≤ T :=
  fun _ _ e => e.elim (fun e => h e) (fun e => k e)

def via (R S : Test A) : Test A where
  rel x y := ∃ u v, R x u ∧ S u v ∧ R v y
  br := by
    apply A.exists_of (f := Prod.fst) measurable_fst
    · exact fun _ _ ⟨_,h,_⟩ => R.ambient h
    intro f hf
    apply A.exists_of hf
    · exact fun _ _ h => S.ambient h.2.1
    intro g hg
    exact (R.br.pull measurable_fst hf).conj
      ((S.br.pull hf hg).conj (R.br.pull hg measurable_snd))
  ambient _ _ h := by
    obtain ⟨_,_,h,k,l⟩ := h
    exact A.join (R.ambient h) (A.join (S.ambient k) (R.ambient l))
  self _ := ⟨_,_,R.self _,S.self _,R.self _⟩
  rev _ _ h := by
    obtain ⟨_,_,h,k,l⟩ := h
    exact ⟨_,_,R.rev l,S.rev k,R.rev h⟩

theorem via_outer (R S : Test A) : R ≤ R.via S :=
  fun _ _ h => ⟨_,_,h,S.self _,R.self _⟩

theorem via_inner (R S : Test A) : S ≤ R.via S :=
  fun _ _ h => ⟨_,_,R.self _,h,R.self _⟩

theorem via_mono {U : Test A} (h : R ≤ S) (k : T ≤ U) : R.via T ≤ S.via U := by
  rintro _ _ ⟨_,_,h₁,h₂,h₃⟩
  exact ⟨_,_,h h₁,k h₂,h h₃⟩

def path (R : Test A) : ℕ → PairRel X
  | 0 => Eq
  | n+1 => fun x y => ∃ z, R x z ∧ path R n z y

theorem path_zero (h : R.path 0 x y) : x = y := h

theorem path_self (R : Test A) (n : ℕ) (x) : R.path n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨_,R.self _,ih⟩

theorem path_ambient (h : R.path n x y) : A.link x y := by
  induction n generalizing x with
  | zero => rw [path_zero h]; exact A.refl
  | succ n ih =>
    obtain ⟨_,h,k⟩ := h
    exact A.join (R.ambient h) (ih k)

theorem path_add (h : R.path m x y) (k : R.path n y z) : R.path (m+n) x z := by
  induction m generalizing x with
  | zero => rw [zero_add,path_zero h]; exact k
  | succ m ih =>
    obtain ⟨u,h,l⟩ := h
    rw [Nat.succ_add]
    exact ⟨_,h,ih l⟩

theorem path_split (h : R.path (m+n) x y) : ∃ z, R.path m x z ∧ R.path n z y := by
  induction m generalizing x with
  | zero => rw [zero_add] at h; exact ⟨_,rfl,h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    obtain ⟨u,h,k⟩ := h
    obtain ⟨z,l,r⟩ := ih k
    exact ⟨z,⟨u,h,l⟩,r⟩

theorem step (h : R x y) : R.path 1 x y := ⟨_,h,rfl⟩

theorem path_rev (h : R.path n x y) : R.path n y x := by
  induction n generalizing x with
  | zero => exact (path_zero h).symm
  | succ n ih =>
    obtain ⟨_,h,l⟩ := h
    exact path_add (ih l) (step (R.rev h))

theorem path_mono (h : R.path m x y) (hle : m ≤ n) : R.path n x y := by
  rw [← Nat.add_sub_of_le hle]
  exact path_add h (R.path_self _ _)

theorem path_map (h : R.path n x y) (hle : R ≤ S) : S.path n x y := by
  induction n generalizing x with
  | zero => exact path_zero h
  | succ n ih =>
    obtain ⟨_,h,l⟩ := h
    exact ⟨_,hle h,ih l⟩

theorem br_path [MeasurableEq X] (R : Test A) (n : ℕ) : BR (R.path n) := by
  induction n with
  | zero => exact BR.diag
  | succ n ih =>
    rw [path]
    apply A.exists_of (f := Prod.fst) measurable_fst
    · exact fun _ _ h => R.ambient h.1
    intro g hg
    exact (R.br.pull measurable_fst hg).conj (ih.pull hg measurable_snd)

variable [MeasurableEq X]

def power (R : Test A) (n : ℕ) : Test A where
  rel := R.path n
  br := R.br_path n
  ambient _ _ h := path_ambient h
  self := R.path_self n
  rev _ _ h := path_rev h

theorem le_power (R : Test A) (h : 1 ≤ n) : R ≤ R.power n :=
  fun _ _ a => path_mono (step a) h

theorem power_le (h : R ≤ S) (hl : n ≤ m) : R.power n ≤ S.power m :=
  fun _ _ e => path_mono (path_map e h) hl

theorem via_power (h : R ≤ T.power m) (k : S ≤ T.power n) :
    R.via S ≤ T.power (m+n+m) := by
  rintro _ _ ⟨_,_,a,b,c⟩
  exact path_add (path_add (h a) (k b)) (h c)

theorem power_power (h : R ≤ S.power m) (n : ℕ) : R.power n ≤ S.power (n*m) := by
  intro x y e
  induction n generalizing x with
  | zero => rw [zero_mul]; exact path_zero (R := R) e
  | succ n ih =>
    obtain ⟨z,hz,hk⟩ := e
    rw [Nat.succ_mul,add_comm]
    exact path_add (h hz) (ih hk)

end Test

def Part.test (R : Part A) : Test A where
  rel := R.rel
  br := R.br
  ambient := R.ambient
  self := R.refl
  rev := fun _ _ h => R.rev h

end SolvableHyperfinite
