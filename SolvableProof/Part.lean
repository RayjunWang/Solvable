import SolvableProof.Ambient

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

/-- Total Borel equivalence inside the countable ambient relation. -/
structure Part (A : Ambient X) where
  rel : PairRel X
  br : BR rel
  ambient : ∀ ⦃x y⦄, rel x y → A.link x y
  equiv : Equivalence rel

namespace Part
variable {A : Ambient X} {R S : Part A} {x y z : X}

instance : CoeFun (Part A) (fun _ => X → X → Prop) := ⟨Part.rel⟩

theorem refl (R : Part A) (x : X) : R x x := R.equiv.refl _
theorem rev (R : Part A) (h : R x y) : R y x := R.equiv.symm h
theorem join (R : Part A) (h : R x y) (k : R y z) : R x z := R.equiv.trans h k
theorem change (R : Part A) (h : R x y) : R x z ↔ R y z :=
  ⟨R.join (R.rev h),R.join h⟩

def diag [MeasurableEq X] (A : Ambient X) : Part A where
  rel := Eq
  br := BR.diag
  ambient _ _ h := by subst_vars; exact A.refl
  equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

def full [MeasurableEq X] (A : Ambient X) : Part A where
  rel := A.link
  br := A.br
  ambient _ _ h := h
  equiv := A.equiv

def meet (R S : Part A) : Part A where
  rel x y := R x y ∧ S x y
  br := R.br.both S.br
  ambient _ _ h := R.ambient h.1
  equiv := ⟨fun _ => ⟨R.refl _,S.refl _⟩,fun h => ⟨R.rev h.1,S.rev h.2⟩,
    fun h k => ⟨R.join h.1 k.1,S.join h.2 k.2⟩⟩

def nest (R S : Part A) := ∀ ⦃x y⦄, R x y → S x y

theorem nest.refl (R : Part A) : R.nest R := fun _ _ h => h
theorem nest.trans {T : Part A} (h : R.nest S) (k : S.nest T) : R.nest T :=
  fun _ _ a => k (h a)

def tail (F : ℕ → Part A) (k : ℕ) : Part A where
  rel x y := ∀ n, k ≤ n → F n x y
  br := BM.all fun n => (BM.const _).imp (F n).br
  ambient _ _ h := (F _).ambient (h k le_rfl)
  equiv := ⟨fun _ n _ => (F n).refl _, fun h n hn => (F n).rev (h n hn),
    fun h k n hn => (F n).join (h n hn) (k n hn)⟩

theorem tail_mono (F : ℕ → Part A) {k l} (h : k ≤ l) : (tail F k).nest (tail F l) :=
  fun _ _ a n hn => a n (h.trans hn)

theorem bm_ex (R : Part A) {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∃ y, R (f z) y ∧ p z y) :=
  A.exists_of hf (p := fun z y => R (f z) y ∧ p z y)
    (fun _ _ h => R.ambient h.1) (fun _ hg => (R.br.pull hf hg).conj (hp _ hg))

theorem bm_all (R : Part A) {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∀ y, R (f z) y → p z y) :=
  A.forall_of hf (p := fun z y => R (f z) y)
    (fun _ _ h => R.ambient h) (fun _ hg => R.br.pull hf hg) hp

def sat (R : Part A) (V : X → Prop) (x : X) := ∃ y, R x y ∧ V y

theorem sat_iff (R : Part A) {V : X → Prop} (h : R x y) : R.sat V x ↔ R.sat V y :=
  exists_congr fun _ => and_congr (R.change h) Iff.rfl

theorem bm_sat (R : Part A) {V : X → Prop} (h : BM V) : BM (R.sat V) :=
  R.bm_ex (p := fun _ y => V y) measurable_id (fun _ hg => h.pull hg)

def byLabel [MeasurableEq X] [MeasurableEq Y] (A : Ambient X) (f : X → Y)
    (hf : Measurable f) : Part A where
  rel x y := A.link x y ∧ f x = f y
  br := A.br.conj (BM.eq (hf.comp measurable_fst) (hf.comp measurable_snd))
  ambient _ _ h := h.1
  equiv := ⟨fun _ => ⟨A.refl,rfl⟩,fun h => ⟨A.rev h.1,h.2.symm⟩,
    fun h k => ⟨A.join h.1 k.1,h.2.trans k.2⟩⟩

end Part
end SolvableHyperfinite
