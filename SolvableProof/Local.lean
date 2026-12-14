import MetabelianProof.PaletteDistinct
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

set_option autoImplicit false
noncomputable section
namespace SolvableHyperfinite

open scoped Pointwise
open LocalHirschHyperfinite.FiniteNeighborColoring

variable {G X A B C I : Type*} [Group G] [MulAction G X]

/-- A finite list of queries to translates of the original observation suffices. -/
def Reads (G : Type*) [Group G] [MulAction G X] (f : X → A) (q : X → B) : Prop :=
  ∃ V : Finset G, ∀ x y : X, (∀ g ∈ V, f (g • x) = f (g • y)) → q x = q y

variable {f : X → A} {q : X → B} {r : X → C}

theorem reads_id (G : Type*) [Group G] [MulAction G X] (f : X → A) : Reads G f f := by
  classical
  exact ⟨{1},fun x y h => by simpa using h 1 (by simp)⟩

theorem reads_const (G : Type*) [Group G] [MulAction G X] (f : X → A) (b : B) :
    Reads G f (fun _ => b) := ⟨∅,fun _ _ _ => rfl⟩

theorem Reads.comp (hq : Reads G f q) (u : B → C) :
    Reads G f (fun x => u (q x)) := by
  obtain ⟨V,hV⟩ := hq
  exact ⟨V,fun x y h => congrArg u (hV x y h)⟩

theorem Reads.pair (hq : Reads G f q) (hr : Reads G f r) :
    Reads G f (fun x => (q x,r x)) := by
  classical
  obtain ⟨V,hV⟩ := hq
  obtain ⟨W,hW⟩ := hr
  exact ⟨V ∪ W,fun x y h => Prod.ext
    (hV x y (fun g hg => h g (Finset.mem_union_left _ hg)))
    (hW x y (fun g hg => h g (Finset.mem_union_right _ hg)))⟩

theorem Reads.move (hq : Reads G f q) (g : G) :
    Reads G f (fun x => q (g • x)) := by
  classical
  obtain ⟨V,hV⟩ := hq
  refine ⟨V.image (· * g),fun x y h => hV _ _ (fun a ha => ?_)⟩
  simpa only [mul_smul] using h (a*g) (Finset.mem_image_of_mem _ ha)

theorem Reads.trans (hq : Reads G f q) (hr : Reads G q r) : Reads G f r := by
  classical
  obtain ⟨W,hW⟩ := hr
  obtain ⟨V,hV⟩ := hq
  refine ⟨V * W, fun x y h => hW _ _ (fun w hw => hV _ _ (fun v hv => ?_))⟩
  simpa only [mul_smul] using h (v*w) (Finset.mul_mem_mul hv hw)

theorem reads_pi [Finite I] {u : X → I → B} (h : ∀ i, Reads G f (fun x => u x i)) :
    Reads G f u := by
  classical
  letI := Fintype.ofFinite I
  unfold Reads at h
  choose V hV using h
  refine ⟨Finset.univ.biUnion V,fun x y e => funext (fun i => hV i x y ?_)⟩
  exact fun g hg => e _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩)

theorem Reads.by_cases {p : X → Prop} {r : X → B} [DecidablePred p]
    (hp : Reads G f p) (hq : Reads G f q) (hr : Reads G f r) :
    Reads G f (fun x => if p x then q x else r x) := by
  classical
  obtain ⟨V,hV⟩ := hp.pair (hq.pair hr)
  refine ⟨V,fun x y h => ?_⟩
  obtain ⟨e,d,c⟩ := Prod.mk.inj (hV x y h) |>.imp_right Prod.mk.inj
  by_cases he : p x
  · simp only [if_pos he, if_pos (e.mp he),d]
  · simp only [if_neg he, if_neg (show ¬ p y by rwa [← e]),c]

theorem Reads.prop {p t : X → Prop} (hp : Reads G f p) (ht : Reads G f t)
    (op : Prop → Prop → Prop) : Reads G f (fun x => op (p x) (t x)) :=
  (hp.pair ht).comp (fun v => op v.1 v.2)

theorem reads_ex [Finite I] {u : X → I → Prop} (h : ∀ i, Reads G f (fun x => u x i)) :
    Reads G f (fun x => ∃ i, u x i) := (reads_pi h).comp (fun t => ∃ i, t i)

theorem reads_lift {u : X → B} {r : X → C} (hu : Reads G f u)
    (h : ∀ x y, u x = u y → r x = r y) : Reads G f r := by
  obtain ⟨V,hV⟩ := hu
  exact ⟨V,fun x y he => h x y (hV x y he)⟩

theorem reads_choose [Finite I] {p : X → I → Prop}
    (hp : ∀ i, Reads G f (fun x => p x i)) (h : ∀ x, ∃ i, p x i) :
    ∃ u : X → I, Reads G f u ∧ ∀ x, p x (u x) := by
  classical
  let u (x : X) := (h x).choose
  refine ⟨u,reads_lift (reads_pi hp) ?_,fun x => (h x).choose_spec⟩
  intro x y e
  unfold u
  have congrChoose (s t : I → Prop) (hu : ∃ i,s i) (hv : ∃ i,t i) (e' : s = t) :
      hu.choose = hv.choose := by subst t; rfl
  exact congrChoose _ _ _ _ e

theorem reads_shift [Finite I] {g : I → G} {u : X → I} (hu : Reads G f u)
    (hq : Reads G f q) : Reads G f (fun x => q (g (u x) • x)) :=
  (hu.pair (reads_pi (u := fun x i => q (g i • x)) (fun i => hq.move _))).comp
    (fun z => z.2 z.1)

theorem Reads.finite_range [Finite A] (h : Reads G f q) : (Set.range q).Finite := by
  classical
  obtain ⟨V,hV⟩ := h
  let row (x : X) := fun a : V => f (a.val • x)
  have e (x y : X) (hxy : row x = row y) : q x = q y :=
    hV x y (fun g hg => congrFun hxy ⟨g,hg⟩)
  let code (u : Set.range q) := row u.property.choose
  have hI : Function.Injective code := by
    intro x y hxy
    exact Subtype.ext ((x.property.choose_spec.symm.trans (e _ _ hxy)).trans y.property.choose_spec)
  exact Finite.of_injective code hI

section Greedy

variable {d m : ℕ} (s : Fin d → G)

theorem greedy_preserves (edge : Fin d → X → X) (hs : Symmetric edge) (seed : X → ℕ) :
    ∀ i x, seed x ≠ seed (edge i x) → greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
  have low (x : X) (i : Fin d) (hle : seed (edge i x) < seed x) :
      greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
    change greedyState edge seed (seed x+1) x ≠ greedyState edge seed (seed (edge i x)+1) (edge i x)
    rw [greedyState,if_pos rfl]
    have h := greedyState_stabilizes edge seed (edge i x) hle
    unfold greedyColor at h
    rw [← h]
    exact freshColor_ne _ i
  intro i x hn
  cases lt_or_gt_of_ne hn with
  | inl h =>
    obtain ⟨j,hj⟩ := hs i x (fun he => hn (congrArg seed he.symm))
    have ha := low (edge i x) j (by rwa [hj])
    rw [hj] at ha
    exact ha.symm
  | inr h => exact low x i h

theorem reads_greedy_state {seed : X → ℕ} (h : Reads G f seed) (n : ℕ) :
    Reads G f (greedyState (fun i x => s i • x) seed n) := by
  induction n with
  | zero => exact reads_const _ _ _
  | succ n ih =>
    let u := greedyState (fun i x => s i • x) seed n
    have hr := (h.pair ih).pair (reads_pi (u := fun x i => u (s i • x)) (fun i => ih.move _))
    refine reads_lift hr ?_
    intro x y he
    rcases Prod.mk.inj he with ⟨h₁,h₂⟩
    obtain ⟨ha,hb⟩ := Prod.mk.inj h₁
    change u x = u y at hb
    simp only [greedyState,ha]
    split
    · exact congrArg freshColor h₂
    · exact hb

theorem reads_greedy {seed : X → ℕ} (h : Reads G f seed) (hb : ∀ x, seed x < m) :
    Reads G f (greedyColor (fun i x => s i • x) seed) := by
  refine reads_lift (h.pair (reads_pi
    (u := fun x (i : Fin m) => greedyState (fun j y => s j • y) seed (i.val+1) x)
    (fun i => reads_greedy_state s h _))) ?_
  intro x y e
  obtain ⟨ex,ev⟩ := Prod.mk.inj e
  simpa only [greedyColor,ex] using congrFun ev ⟨seed x,hb x⟩

theorem reads_reduction (B : ℕ) {u : X → Fin m} (h : Reads G f u) :
    Reads G f (reduceDistinct B (fun i x => s i • x) u) := by
  refine reads_lift (h.pair (reads_pi (u := fun x i => u (s i • x)) (fun i => h.move _))) ?_
  intro x y e
  obtain ⟨ex,ev⟩ := Prod.mk.inj e
  exact reduceDistinct_congr B _ _ ex (congrFun ev)

end Greedy

end SolvableHyperfinite
