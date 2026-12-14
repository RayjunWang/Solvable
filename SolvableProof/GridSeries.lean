import SolvableProof.GridOneRound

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


structure Series (E : Bridge B S C) (t p : ℕ) where
  cost : ℕ → ℕ
  T : ℕ → ℕ
  N : ℕ → ℕ
  ge : ∀ i, t ≤ T i
  lt : ∀ i, T i < N i
  next : ∀ i, T (i+1) = 20*N i
  batch : ∀ i, Batch E t (T i) p (cost i) (cost (i+1)) (N i)

theorem series [Group.FG D] [Group.FG H] (E : Bridge B S C)
    (hi : ∀ s ∈ S, s⁻¹ ∈ S) (t p b : ℕ) :
    ∃ z : Series E t p, z.cost 0 = b := by
  choose c n hcn using fun (v : ℕ × ℕ) => prepare_batch E hi t v.1 p v.2
  let steps : ℕ → ℕ × ℕ := Nat.rec (t,b) (fun _ v => (20*n v,c v))
  have hg (i : ℕ) : t ≤ (steps i).1 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      change t ≤ 20*n (steps i)
      have h := (hcn (steps i)).1
      omega
  exact ⟨⟨fun i => (steps i).2,fun i => (steps i).1,fun i => n (steps i),
    hg,fun i => (hcn (steps i)).1,fun _ => rfl,fun i => (hcn (steps i)).2⟩,rfl⟩

namespace Series

variable {p n M R t' : ℕ} (z : Series E t p) {L F L' η h : Finset G}

theorem run_prefix [Finite Y] (f : X → Y) (h η : Finset G) (hR : M ≤ R)
    (hL : ∀ g ∈ L, ∃ b, C.W 1 b ∧ b.val = g)
    (hn : ∀ i < n, z.N i ≤ M)
    (hF : ∀ a, C.W (2*M) a → a.val ∈ F)
    (hp : ∀ i < n, Packed C S L' (z.N i) p X Y)
    (he : ∀ i < n, E.Enough (z.T i) t')
    (W' : Finset G) :
    ∃ W : ℕ → Finset G, W n = W' ∧ ∀ᶠ U : Finset G in atTop,
      Run B S F t t' h R M (z.cost 0) (z.cost n) f (Ready f S L U L' η)
        (fun x => ∃ i < n, ¬ C.K f (z.T i) (W i) x < C.K f (z.T (i+1)) (W (i+1)) x) := by
  induction n generalizing W' with
  | zero =>
    refine ⟨fun _ => W',rfl,Eventually.of_forall (fun U => ?_)⟩
    exact Run.idle.restrict (by simp)
  | succ n ih =>
    have hnm := hn n (by omega)
    obtain ⟨W₀,h₀⟩ := one_round E f (z.lt n) (z.ge n) (hnm.trans hR)
      (fun a ha => hF a (C.mono (by omega) ha)) hL (z.batch n) (hp n (by omega))
      (he n (by omega)) h η W' L' (fun _ h => h)
    obtain ⟨W,hw,hW⟩ := ih (fun i hi => hn i (by omega)) (fun i hi => hp i (by omega))
      (fun i hi => he i (by omega)) W₀
    let w := fun i => if i ≤ n then W i else W'
    refine ⟨w,by simp [w],?_⟩
    filter_upwards [hW,h₀] with U hu hv
    refine (hu.join (hv.grow hnm)).restrict ?_
    rintro x ⟨i,hi,hx⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact Or.inl ⟨i,hl,by simpa only [w,if_pos hl.le,if_pos (show i+1 ≤ n from hl)] using hx⟩
    · right
      simpa only [w,if_pos le_rfl,if_neg (Nat.not_succ_le_self _),hw,z.next] using hx

theorem valid_all [Group.FG H] (z : Series E t p) :
    ∃ n, ∀ (X : Type u) [MulAction G X] (Y : Type) (f : X → Y)
      (W : ℕ → Finset G) (x : X), ∃ i < n,
        ¬ C.K f (z.T i) (W i) x < C.K f (z.T (i+1)) (W (i+1)) x := by
  obtain ⟨n,hn⟩ := chain_stop (fun i => C.possibilities (z.T i))
  exact ⟨n,fun X _ Y f W x => hn _ (fun i => C.k_mem f _ _ x)⟩

end Series
end SolvableHyperfinite.Grid
