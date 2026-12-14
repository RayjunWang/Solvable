import SolvableProof.Paste

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

/-- Finite union of tests. -/
def gather {A : Ambient X} {I : Type} [Finite I] (T : I → Test A) : Test A where
  rel x y := x = y ∨ ∃ i, T i x y
  br := BR.diag.disj (BM.ex fun i => (T i).br)
  ambient _ _ h := by rcases h with rfl|⟨i,h⟩; exact A.refl; exact (T i).ambient h
  self _ := Or.inl rfl
  rev _ _ h := by rcases h with rfl|⟨i,h⟩; exact Or.inl rfl; exact Or.inr ⟨i,(T i).rev h⟩

theorem gather_control [Finite I] {T : I → Test D.toAmbient} (h : ∀ i, H.Controls (T i)) :
    H.Controls (gather T) := by
  letI := Fintype.ofFinite I
  apply Controls.finite Finset.univ T (fun i _ => h i)
  rintro x y (rfl|⟨i,hi⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨i,Finset.mem_univ _,hi⟩

def basic (H : Home D) (d : ℕ) : Trace G X :=
  fun x g y => D.J d x g y ∧ H.row d x y

def includeMoves (H : Home D) (d : ℕ) (P : Trace G X) : Trace G X :=
  fun x g y => basic H d x g y ∨ P x g y

def demand (H : Home D) (d : ℕ) (P : Trace G X) : Trace G X :=
  Walk (includeMoves H d P) d

def earlier (s : Serial J) (i : J) {Q : J → Job D I}
    (Y : ∀ j, s.Before j i → Answer (Q j) b) : Trace G X :=
  fun x g y => ∃ j, ∃ h : s.Before j i, (Y j h).Uses x g y

def requests (s : Serial J) (i : J) (H : Home D) (d : ℕ) {Q : J → Job D I}
    (Y : ∀ j, s.Before j i → Answer (Q j) b) := demand H d (earlier s i Y)

def Success (s : Serial J) (H : Home D) (Q : J → Job D I) (d : J → ℕ)
    (Y : ∀ j, Answer (Q j) b) :=
  ∀ i, (Y i).Valid H (requests s i H (d i) (Q := Q) fun j _ => Y j)

variable [Finite I] {Q : J → Job D I} {s : Serial J} {i : J}
  {Y : ∀ j, s.Before j i → Answer (Q j) b}

def mass {P : Job D I} (a : Answer P b) : Test D.toAmbient :=
  gather fun l => (a.layer l).F.test

theorem mass_iff {P : Job D I} {a : Answer P b} :
    mass a x y ↔ x = y ∨ ∃ g, a.Uses x g y := by
  constructor
  · rintro (he|⟨l,he|⟨j,hj⟩⟩)
    · exact Or.inl he
    · exact Or.inl he
    obtain ⟨g,hg⟩ := (a.layer l).enough j hj
    exact Or.inr ⟨_,l,hg⟩
  · rintro (he|⟨g,l,h⟩)
    · exact Or.inl he
    · exact Or.inr ⟨l,Or.inr ((a.layer l).occurs h)⟩

def pool (s : Serial J) (i : J) {Q : J → Job D I}
    (Y : ∀ j, s.Before j i → Answer (Q j) b) : Test D.toAmbient :=
  gather fun j : s.prev i => mass (Y j.val (s.mem.mp j.property))

theorem pool_iff : pool s i Y x y ↔ x = y ∨ ∃ g, earlier s i Y x g y := by
  constructor
  · rintro (e|⟨j,h⟩)
    · exact Or.inl e
    rcases mass_iff.mp h with e|⟨g,e⟩
    · exact Or.inl e
    · exact Or.inr ⟨_,j.val,s.mem.mp j.property,e⟩
  · rintro (e|⟨g,j,h,hg⟩)
    · exact Or.inl e
    · exact Or.inr ⟨⟨j,s.mem.mpr h⟩,mass_iff.mpr (Or.inr ⟨g,hg⟩)⟩

theorem pool_control (h : ∀ j (hj : s.Before j i), (Y j hj).Control H) :
    H.Controls (pool s i Y) :=
  gather_control fun _ => gather_control fun _ => h _ _ _

theorem request_path (h : requests s i H d Y x g y) : H.travel (pool s i Y) d x y := by
  apply Walk.path h
  rintro a k z (e|e)
  · exact Or.inl ⟨e.1.u,e.2⟩
  · exact Or.inr (pool_iff.mpr (Or.inr ⟨_,e⟩))

theorem lift_request (h : H.travel (pool s i Y) d x y) :
    ∃ g, requests s i H d Y x g y := by
  apply Walk.lift (T := H.step (pool s i Y) d) h
  rintro a z (⟨⟨g,h⟩,e⟩|e)
  · exact ⟨g,Or.inl ⟨h,e⟩⟩
  rcases pool_iff.mp e with rfl|⟨g,e⟩
  · exact ⟨1,Or.inl ⟨.refl _ _ _,(H.row _).refl _⟩⟩
  · exact ⟨g,Or.inr e⟩

theorem pool_mono {j : J} (Z : ∀ i, Answer (Q i) b) (h : s.Before i j) :
    pool s i (Q := Q) (fun r _ => Z r) ≤ pool s j (Q := Q) (fun r _ => Z r) := by
  intro x y e
  rcases pool_iff.mp e with e|⟨g,k,hk,he⟩
  · exact pool_iff.mpr (Or.inl e)
  · exact pool_iff.mpr (Or.inr ⟨g,k,s.trans hk h,he⟩)

end Merge

end Sys
end SolvableHyperfinite
