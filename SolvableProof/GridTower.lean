import SolvableProof.GridAccept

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
  {n i : ℕ} {F V W h : Finset G} {L : Finset D}

structure Stack (B : Alphabet D) (S F : Finset G) (L : Finset D)
    (n i t : ℕ) (f : X → Y) (V : Finset G) where
  patches : Fin n → Paint D f S F
  r : X → D
  rr : Reads G f r
  mem : ∀ x, r x ∈ L
  agree : ∀ x (d : D), B.W 1 d →
    (∀ j, clear (patches j) x) → (∀ j, clear (patches j) (d • x)) →
    i ≤ dim (B.K f t V x) → i ≤ dim (B.K f t V (d • x)) →
    f (r x • x) = f (r (d • x) • d • x)

theorem add_stage [Group.FG D] (s : Stage A B S t)
    (hF : s.offsets ⊆ F) (hL : B.F s.length ⊆ L)
    [Finite Y] (f : X → Y) (tail : Stack B S F L n (i+1) s.t' f W) :
    ∃ V, Nonempty (Stack B S F L (n+1) i t f V) := by
  obtain ⟨h,hh⟩ := (more_periods B s.t' s.length f W).exists
  obtain ⟨p,hp⟩ := s.run F hF X Y f h
  obtain ⟨V,hv,hsub⟩ := (hp.and (eventually_ge_atTop h)).exists
  obtain ⟨r,hr,hw,he⟩ := choose_value B f s.length (clear_r p)
  let ok := Accept B f t s.t' h V i s.length (clear p)
  have ho : Reads G f ok := reads_accept B f _ _ _ _ _ _ (clear_r p)
  let v := fun x => if ok x then r x else tail.r x
  let q : Fin (n+1) → Paint D f S F := Fin.cases p tail.patches
  have hm (x : X) : v x ∈ L := by
    unfold v
    split
    · exact hL (B.mem.mpr (hw x))
    · exact tail.mem x
  refine ⟨V,⟨⟨q,v,Reads.by_cases ho hr tail.rr,hm,?_⟩⟩⟩
  intro x d hd h₁ h₂ hix hiy
  have hx : clear p x := by simpa only [q,Fin.cases_zero] using h₁ 0
  have hy : clear p (d • x) := by simpa only [q,Fin.cases_zero] using h₂ 0
  have transfer (y : X) (a : D) (ha : B.W 1 a) (hy : clear p y) (hz : clear p (a • y))
      (hi : i ≤ dim (B.K f t V (a • y))) (hy' : ok y) : ok (a • y) :=
    Accept.transfer hy' s.le hsub (hv y (Accept.good hy' hy)) ha hy hz hi
  have hd' := B.inverse hd
  by_cases hox : ok x
  · have hoy := transfer x d hd hx hy hiy hox
    have hs := hv x (Accept.good hox hx)
    have hs' := hv (d • x) (Accept.good hoy hy)
    simp only [v,if_pos hox,if_pos hoy]
    apply he x _ hx hy
    exact Set.Subset.antisymm (by simpa only [inv_smul_smul] using value_subset hs' hy hd')
      (value_subset hs hx hd)
  · have hoy : ¬ ok (d • x) := by
      intro h'
      have ht := transfer _ _ hd' hy (by simpa only [inv_smul_smul] using hx)
        (by simpa only [inv_smul_smul] using hix) h'
      rw [inv_smul_smul] at ht
      exact hox ht
    simp only [v,if_neg hox,if_neg hoy]
    exact tail.agree x d hd (fun j => by simpa only [q,Fin.cases_succ] using h₁ j.succ)
      (fun j => by simpa only [q,Fin.cases_succ] using h₂ j.succ)
      (gain hix s.le hsub hh hox) (gain hiy s.le hsub hh hoy)

theorem tower [Group.FG D] (hDA : D ≤ A) (B : Alphabet D) (S : Finset G)
    (hs : 1 ∈ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S) (n i t : ℕ) (hi' : abelianRank D < i+n) :
    ∃ (F : Finset G) (L : Finset D), (∀ a ∈ F, a ∈ A) ∧
      ∀ (F' : Finset G) (L' : Finset D), F ⊆ F' → L ⊆ L' →
      ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y),
        ∃ V, Nonempty (Stack B S F' L' n i t f V) := by
  induction n generalizing i t with
  | zero =>
    refine ⟨∅,{1},by simp,?_⟩
    intro F L hf hl X _ Y _ f
    refine ⟨∅,⟨⟨Fin.elim0,fun _ => 1,reads_const _ _ _,fun _ => hl (by simp),?_⟩⟩⟩
    intro x d hd hx hy h _
    have he := h.trans (dim_le _)
    omega
  | succ n ih =>
    obtain ⟨s⟩ := stage hDA B S hs hi t
    obtain ⟨F,L,hF,h⟩ := ih (i+1) s.t' (by omega)
    refine ⟨s.offsets ∪ F,B.F s.length ∪ L,?_,?_⟩
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (s.inA a) (hF a)
    intro F' L' h₁ h₂ X _ Y _ f
    obtain ⟨W,⟨tail⟩⟩ := h F' L' (Finset.subset_union_right.trans h₁)
      (Finset.subset_union_right.trans h₂) X Y f
    exact add_stage s (Finset.subset_union_left.trans h₁) (Finset.subset_union_left.trans h₂)
      f tail

end SolvableHyperfinite.Grid
