import SolvableProof.GridEscape

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {A : Subgroup G} [A.Normal] [IsMulCommutative A]

/-- The budgets seen after j sweeps. The observation parameters are chosen
in the reverse order, as part of the last field. -/
structure Progress (A : Subgroup G) (B : Alphabet D) (S : Finset G) (t j : ℕ) where
  out : ℕ
  height : ℕ
  limit : ℕ
  offsets : Finset G
  next : Finset G
  inA : ∀ a ∈ offsets, a ∈ A
  nextA : ∀ a ∈ next, a ∈ A
  run : ∀ m ≥ height, ∀ R ≥ m, ∀ t' ≥ limit, ∀ F : Finset G, offsets ⊆ F →
    ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (h W : Finset G),
    ∃ p : Paint D f S F, Safe p B t t' h (2*R) out ∧ Growth B t t' h R m p next W j

theorem progress [Group.FG D] (hDA : D ≤ A) (B : Alphabet D) (S : Finset G)
    (hs : 1 ∈ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S) (t j : ℕ) :
    Nonempty (Progress A B S t j) := by
  induction j with
  | zero =>
    refine ⟨⟨0,0,t,∅,∅,by simp,by simp,?_⟩⟩
    intro m hm R hr t' ht F hF X _ Y _ f h W
    exact ⟨_,safe_empty D f S F B t t' h (2*R) 0,fun _ _ _ =>
      Eventually.of_forall (fun _ _ _ _ _ _ => Nat.zero_le _)⟩
  | succ j ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨s⟩ := have_sweep hDA B S hs hi p.next p.nextA t p.out
    refine ⟨⟨s.out,max p.height s.height,max p.limit s.limit,p.offsets ∪ s.offsets,s.next,
      ?_,s.nextA,?_⟩⟩
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (p.inA a) (s.inA a)
    intro m hm R hr t' ht F hF X _ Y _ f h W
    have hm' := (le_max_right _ _).trans hm
    obtain ⟨U,L,η,hl,hη,htr,hplay⟩ := s.play R (hm'.trans hr) t'
      ((le_max_right _ _).trans ht) F (Finset.subset_union_right.trans hF) X Y f h W
    obtain ⟨q,hq,hg⟩ := p.run m ((le_max_left _ _).trans hm) R hr t'
      ((le_max_left _ _).trans ht) F (Finset.subset_union_left.trans hF) X Y f h U
    obtain ⟨w,hw,hb,he⟩ := hplay q hq
    exact ⟨w,hb,growth_next hg hw he hm' hl hη htr⟩

def ShortAt (B : Alphabet D) (f : X → Y) (t t' : ℕ) (h V : Finset G) (k : ℕ)
    (Y₀ : X → Prop) (x : X) :=
  ∀ d, Route B Y₀ (k+1) x d → ∃ a, Route B Y₀ k x a ∧
    f (a • x) = f (d • x) ∧ B.K f t' h (a • x) = B.K f t' h (d • x)

structure Stage (A : Subgroup G) (B : Alphabet D) (S : Finset G) (t : ℕ) where
  t' : ℕ
  le : t ≤ t'
  length : ℕ
  offsets : Finset G
  inA : ∀ g ∈ offsets, g ∈ A
  run : ∀ F : Finset G, offsets ⊆ F →
    ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (h : Finset G),
    ∃ p : Paint D f S F, ∀ᶠ V : Finset G in atTop, ∀ x, Good B f t t' h V x →
      ShortAt B f t t' h V length (clear p) x

theorem stage [Group.FG D] (hDA : D ≤ A) (B : Alphabet D) (S : Finset G)
    (hs : 1 ∈ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S) (t : ℕ) :
    Nonempty (Stage A B S t) := by
  obtain ⟨s⟩ := progress hDA B S hs hi t (Fintype.card (↥S × ↥S)+1)
  let m := s.height
  let k := B.count (m+m)
  let R := m+k+2
  let t' := max s.limit t
  refine ⟨⟨t',le_max_right _ _,k,s.offsets,s.inA,?_⟩⟩
  intro F hF X _ Y _ f h
  obtain ⟨p,_,hg⟩ := s.run m le_rfl R (by unfold R; omega) t' (le_max_left _ _)
    F hF X Y f h ∅
  refine ⟨p,?_⟩
  filter_upwards [growth_finish hg,B.flat (clear_r p) t R,
    B.flat ((reads_id G f).pair (B.k_reads f t' h)) t R] with V hb hf hi' x hx d hd
  have hu : Route B (clear p) (k+1) ((1:D) • x) d := by simpa using hd
  obtain ⟨a,ha,he⟩ := window_shorten hu (word_one _ 0) (by unfold R; omega)
    le_rfl (by unfold R; omega) (hf x) (hb x hx) le_rfl
  rw [one_smul] at ha
  exact ⟨a,ha,Prod.mk.inj (hi' x a d (B.mono (by unfold R; omega) ha.word)
    (B.mono (by unfold R; omega) hd.word) he)⟩

end SolvableHyperfinite.Grid
