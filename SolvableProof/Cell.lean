import SolvableProof.Test

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

/-- A Borel family of cells. The domain is given by the diagonal. -/
structure Cell (A : Ambient X) where
  rel : PairRel X
  br : BR rel
  ambient : ∀ ⦃x y⦄, rel x y → A.link x y
  rev : ∀ ⦃x y⦄, rel x y → rel y x
  join : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z

namespace Cell

instance : CoeFun (Cell A) (fun _ => PairRel X) := ⟨Cell.rel⟩

def dom (C : Cell A) (x : X) := C x x
def Apart (C : Cell A) (R : PairRel X) :=
  ∀ ⦃x y⦄, C.dom x → C.dom y → R x y → C x y

variable (C : Cell A) {R S : Test A}

theorem src (h : C x y) : C.dom x := C.join h (C.rev h)
theorem dst (h : C x y) : C.dom y := C.src (C.rev h)

theorem bm : BM C.dom := C.br.pull measurable_id measurable_id

def empty (A : Ambient X) : Cell A where
  rel _ _ := False
  br := BM.const _
  ambient _ _ h := h.elim
  rev _ _ h := h
  join _ _ _ h _ := h

def cut {P : X → Prop} (hp : BM P) : Cell A where
  rel x y := P x ∧ P y ∧ C x y
  br := (hp.pull measurable_fst).conj ((hp.pull measurable_snd).conj C.br)
  ambient _ _ h := C.ambient h.2.2
  rev _ _ h := ⟨h.2.1,h.1,C.rev h.2.2⟩
  join _ _ _ h k := ⟨h.1,k.2.1,C.join h.2.2 k.2.2⟩

theorem cut_dom {P : X → Prop} (hp : BM P) : (C.cut hp).dom x ↔ P x ∧ C.dom x :=
  ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1,h.2⟩⟩

def label [MeasurableEq X] [MeasurableEq Y] (A : Ambient X)
    {P : X → Prop} (hp : BM P) {f : X → Y} (hf : Measurable f) : Cell A where
  rel x y := P x ∧ P y ∧ A.link x y ∧ f x = f y
  br := (hp.pull measurable_fst).conj ((hp.pull measurable_snd).conj
    (A.br.conj (BM.eq (hf.comp measurable_fst) (hf.comp measurable_snd))))
  ambient _ _ h := h.2.2.1
  rev _ _ h := ⟨h.2.1,h.1,A.rev h.2.2.1,h.2.2.2.symm⟩
  join _ _ _ h k := ⟨h.1,k.2.1,A.join h.2.2.1 k.2.2.1,h.2.2.2.trans k.2.2.2⟩

def test [MeasurableEq X] : Test A where
  rel x y := x = y ∨ C x y
  br := BR.diag.either C.br
  ambient _ _ h := by rcases h with rfl|e; exact A.refl; exact C.ambient e
  self _ := Or.inl rfl
  rev _ _ h := h.imp Eq.symm (fun e => C.rev e)

def Near (R : Test A) (x : X) := ∃ y, R x y ∧ C.dom y

theorem bm_near (R : Test A) : BM (C.Near R) :=
  A.exists_of (p := fun x y => R x y ∧ C.dom y) measurable_id
    (fun _ _ h => R.ambient h.1)
    (fun _ h => (R.br.pull measurable_id h).conj (C.bm.pull h))

/-- Separation in a double neighborhood makes the expansion functional. -/
def expand (R : Test A) (h : ∀ ⦃x y z⦄, C.dom x → C.dom y → R x z → R z y → C x y) :
    Cell A where
  rel x y := ∃ u v, R x u ∧ C u v ∧ R v y
  br := by
    apply A.exists_of (f := Prod.fst) measurable_fst
    · exact fun _ _ ⟨_,h,_⟩ => R.ambient h
    intro f hf
    apply A.exists_of hf
    · exact fun _ _ h => C.ambient h.2.1
    intro g hg
    exact (R.br.pull measurable_fst hf).conj
      ((C.br.pull hf hg).conj (R.br.pull hg measurable_snd))
  ambient _ _ e := by
    obtain ⟨_,_,a,b,c⟩ := e
    exact A.join (R.ambient a) (A.join (C.ambient b) (R.ambient c))
  rev _ _ e := by
    obtain ⟨_,_,a,b,c⟩ := e
    exact ⟨_,_,R.rev c,C.rev b,R.rev a⟩
  join _ _ _ e f := by
    obtain ⟨_,_,a,b,c⟩ := e
    obtain ⟨_,_,d,j,k⟩ := f
    exact ⟨_,_,a,C.join (C.join b (h (C.dst b) (C.src j) c d)) j,k⟩

theorem expand_dom {h} : (C.expand R h).dom x ↔ C.Near R x := by
  constructor
  · rintro ⟨_,_,a,b,c⟩
    exact ⟨_,a,C.src b⟩
  · rintro ⟨_,a,b⟩
    exact ⟨_,_,a,b,R.rev a⟩

theorem expand_bound [MeasurableEq X] {h} : (C.expand R h).test ≤ R.via C.test := by
  rintro _ _ (rfl|⟨_,_,a,b,c⟩)
  · exact (R.via C.test).self _
  · exact ⟨_,_,a,Or.inr b,c⟩

def Stable (R : Part A) := ∀ ⦃x y⦄, C.dom x → R x y → C x y

/-- Replace each old class that meets the family by its unique containing cell. -/
def absorb (R : Part A) (h : C.Stable R) : Part A where
  rel x y := C x y ∨ (¬ C.dom x ∧ R x y)
  br := C.br.disj ((C.bm.neg.pull measurable_fst).conj R.br)
  ambient _ _ e := e.elim (fun h => C.ambient h) (fun h => R.ambient h.2)
  equiv := by
    constructor
    · intro x
      by_cases a : C.dom x
      · exact Or.inl a
      · exact Or.inr ⟨a,R.refl _⟩
    · rintro x y (a|⟨a,b⟩)
      · exact Or.inl (C.rev a)
      · exact Or.inr ⟨fun e => a (C.dst (h e (R.rev b))),R.rev b⟩
    · rintro x y z (a|⟨a,b⟩) (d|⟨d,e⟩)
      · exact Or.inl (C.join a d)
      · exact (d (C.dst a)).elim
      · exact (a (C.dst (h (C.src d) (R.rev b)))).elim
      · exact Or.inr ⟨a,R.join b e⟩

theorem absorb_nest (R : Part A) (h : C.Stable R) : R.nest (C.absorb R h) := by
  intro x y e
  by_cases a : C.dom x
  · exact Or.inl (h a e)
  · exact Or.inr ⟨a,e⟩

end Cell

end SolvableHyperfinite
