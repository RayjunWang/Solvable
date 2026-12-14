import SolvableProof.Borel

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

/-- Ambient countable equivalence used for Borel quantification. -/
structure Ambient (X : Type*) [MeasurableSpace X] where
  link : X → X → Prop
  equiv : Equivalence link
  move : ℕ → X → X
  bm_move : ∀ n, Measurable (move n)
  enum : ∀ x y, link x y ↔ ∃ n, move n x = y

abbrev PairRel (X : Type*) := X → X → Prop
abbrev BR (R : PairRel X) := BM (fun z : X × X => R z.1 z.2)

namespace BR

variable {R S : PairRel X} {f g : Z → X}

theorem pull (h : BR R) (hf : Measurable f) (hg : Measurable g) :
    BM (fun z => R (f z) (g z)) := BM.pull h (hf.prodMk hg)

theorem flip (h : BR R) : BR (fun x y => R y x) := h.pull measurable_snd measurable_fst

theorem diag [MeasurableEq X] : BR (Eq : PairRel X) := BM.eq measurable_fst measurable_snd

theorem both (h : BR R) (h' : BR S) : BR (fun x y => R x y ∧ S x y) := BM.conj h h'
theorem either (h : BR R) (h' : BR S) : BR (fun x y => R x y ∨ S x y) := BM.disj h h'

theorem ex {I : Type*} [Countable I] {p : I → PairRel X} (h : ∀ i, BR (p i)) :
    BR (fun x y => ∃ i, p i x y) := BM.ex h

theorem all {I : Type*} [Countable I] {p : I → PairRel X} (h : ∀ i, BR (p i)) :
    BR (fun x y => ∀ i, p i x y) := BM.all h

end BR

namespace Ambient

variable (A : Ambient X) {x y z : X}

theorem refl : A.link x x := A.equiv.refl x
theorem rev (h : A.link x y) : A.link y x := A.equiv.symm h
theorem join (h : A.link x y) (k : A.link y z) : A.link x z := A.equiv.trans h k
theorem moves (n) (x : X) : A.link x (A.move n x) := (A.enum _ _).mpr ⟨n,rfl⟩

theorem br [MeasurableEq X] : BR A.link :=
  (BM.ex (r := fun p : X × X => fun n => A.move n p.1 = p.2)
    (fun i => BM.eq ((A.bm_move i).comp measurable_fst) measurable_snd)).of_iff
      fun _ => (A.enum _ _).symm

/-- Borel existential quantification, also on a parameter space. -/
theorem ex {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∃ y, A.link (f z) y ∧ p z y) := by
  apply (BM.ex (r := fun z i => p z (A.move i (f z)))
    fun i => hp _ ((A.bm_move i).comp hf)).of_iff
  intro z
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,A.moves i _,hi⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨i,rfl⟩ := (A.enum _ _).mp hy
    exact ⟨i,h⟩

theorem exists_of {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (ha : ∀ z y, p z y → A.link (f z) y)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∃ y, p z y) :=
  (A.ex hf hp).of_iff fun z =>
    ⟨fun ⟨y,_,h⟩ => ⟨y,h⟩,fun ⟨y,h⟩ => ⟨y,ha z y h,h⟩⟩

theorem all {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∀ y, A.link (f z) y → p z y) := by
  apply (BM.all (r := fun z i => p z (A.move i (f z)))
    fun i => hp _ ((A.bm_move i).comp hf)).of_iff
  intro z
  constructor
  · intro h y hy
    obtain ⟨i,rfl⟩ := (A.enum _ _).mp hy
    exact h i
  · exact fun h i => h _ (A.moves _ _)

theorem forall_of {f : Z → X} {p q : Z → X → Prop} (hf : Measurable f)
    (ha : ∀ z y, p z y → A.link (f z) y)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z)))
    (hq : ∀ g : Z → X, Measurable g → BM (fun z => q z (g z))) :
    BM (fun z => ∀ y, p z y → q z y) :=
  (A.all hf (p := fun z y => p z y → q z y)
    (fun g hg => (hp _ hg).imp (hq _ hg))).of_iff fun z =>
      ⟨fun h y e => h y (ha _ _ e) e, fun h y _ => h y⟩

theorem prop {p : X → Prop} (hp : BM p) :
    BM (fun x => ∃ y, A.link x y ∧ p y) :=
  A.ex measurable_id fun _ h => hp.pull h

def ofMap {I : Type*} [Nonempty I] [Countable I] (R : PairRel X) (he : Equivalence R)
    (v : I → X → X) (hv : ∀ i, Measurable (v i))
    (hi : ∀ x y, R x y ↔ ∃ i, v i x = y) : Ambient X := by
  let e := (exists_surjective_nat I).choose
  have he' : Function.Surjective e := (exists_surjective_nat I).choose_spec
  refine ⟨R,he,fun n => v (e n),fun n => hv _,fun x y => ?_⟩
  rw [hi]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨n,rfl⟩ := he' i
    exact ⟨n,rfl⟩
  · exact fun ⟨n,h⟩ => ⟨e n,h⟩

end Ambient
end SolvableHyperfinite
