import SolvableProof.GridValidity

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


variable {t' R b' b'' M M' : ℕ} {h F : Finset G} {z z' : X → Prop}

/-- An operation on a partially painted space with prescribed budgets. -/
def Run (B : Alphabet D) (S F : Finset G) (t t' : ℕ) (h : Finset G) (R M b b' : ℕ)
    (f : X → Y) (eligible z : X → Prop) :=
  ∀ p : Paint D f S F, Safe p B t t' h (2*R) b →
    ∃ q, Extends p q ∧ Safe q B t t' h (2*R) b' ∧ Barrier B t t' h R M q eligible z

namespace Run

theorem idle : Run B S F t t' h R M b b f eligible (fun _ => False) := by
  intro p hp
  refine ⟨p,fun _ _ h => h,hp,fun _ _ _ => ?_⟩
  exact Eventually.of_forall (fun _ _ _ _ _ h => False.elim h)

theorem restrict (a : Run B S F t t' h R M b b' f eligible z)
    (hz : ∀ x, z' x → z x) :
    Run B S F t t' h R M b b' f eligible z' := by
  intro p hp
  obtain ⟨q,hq,he,hb⟩ := a p hp
  exact ⟨q,hq,he,hb.cover hz⟩

theorem grow (a : Run B S F t t' h R M b b' f eligible z) (hm : M ≤ M') :
    Run B S F t t' h R M' b b' f eligible z := by
  intro p hp
  obtain ⟨q,hq,he,hb⟩ := a p hp
  exact ⟨q,hq,he,hb.mono hm (fun _ _ h => h)⟩

theorem join (a : Run B S F t t' h R M b b' f eligible z)
    (a' : Run B S F t t' h R M b' b'' f eligible z') :
    Run B S F t t' h R M b b'' f eligible (fun x => z x ∨ z' x) := by
  intro p hp
  obtain ⟨q,hq,he,hb⟩ := a p hp
  obtain ⟨r,hr,he',hrb⟩ := a' q he
  exact ⟨r,hq.trans hr,he',(hb.mono le_rfl hr).union hrb⟩

end Run

theorem batch_list [Group.FG D] [Group.FG H] {I : Type*}
    (E : Bridge B S C) (hi : ∀ s ∈ S, s⁻¹ ∈ S) (K : I → Subgroup H)
    (ls : List I) (t b : ℕ) :
    ∃ b' n : ℕ, ∀ N ≥ n, ∀ R ≥ N, ∀ (F : Finset G), (∀ a, C.W (2*N) a → a.val ∈ F) →
    ∀ (X : Type u) [MulAction G X] (Y : Type) (f : X → Y)
      (eligible : X → Prop) (t' : ℕ) (h : Finset G)
      (v : ∀ i, View E (K i) N f eligible),
      (∀ i, (v i).Valid t t' h (2*R)) →
      Run B S F t t' h R N b b' f eligible (fun x => ∃ i ∈ ls, (v i).centered x) := by
  induction ls generalizing b with
  | nil =>
    refine ⟨b,0,?_⟩
    intro N hn R hr F hF X _ Y f eligible t' h v hv
    exact Run.idle.restrict (by simp)
  | cons i ls ih =>
    obtain ⟨L⟩ := have_lens E (K i) t b
    obtain ⟨b',n,hn⟩ := ih L.next
    refine ⟨b',max L.need n,?_⟩
    intro N hN R hr F hF X _ Y f eligible t' h v hv
    have h1 := (le_max_left _ _).trans hN
    have step : Run B S F t t' h R N b L.next f eligible (v i).centered := by
      intro p hp
      obtain ⟨q,hq⟩ := (v i).adds L hi hF p
      exact ⟨q,fun β x hx => (hq β x).mpr (Or.inl hx),
        (v i).safe L h1 (hv i) hq hp,((v i).barrier L h1 hr (hv i) hq hp).mono
          (by unfold Lens.need at h1; omega) (fun _ _ h => h)⟩
    have tail := hn N ((le_max_right _ _).trans hN) R hr F hF X Y f eligible t' h v hv
    refine (step.join tail).restrict ?_
    rintro x ⟨j,hj,hx⟩
    rcases List.mem_cons.mp hj with rfl|hj
    · exact Or.inl hx
    · exact Or.inr ⟨j,hj,hx⟩

abbrev Times (C : Alphabet H) (T p : ℕ) :=
  ↥(C.possibilities T) × Fin (netSize C.letters) × Fin p

/-- All time slots in this round precede the choice of the radius N. -/
def Batch (E : Bridge B S C) (t T p b b' N : ℕ) :=
  ∀ R ≥ N, ∀ F : Finset G, (∀ a, C.W (2*N) a → a.val ∈ F) →
    ∀ (X : Type u) [MulAction G X] (Y : Type) (f : X → Y)
      (eligible : X → Prop) (t' : ℕ) (h : Finset G)
      (v : ∀ i : Times C T p, View E i.1.val N f eligible),
      (∀ i, (v i).Valid t t' h (2*R)) →
      Run B S F t t' h R N b b' f eligible (fun x => ∃ i, (v i).centered x)

theorem prepare_batch [Group.FG D] [Group.FG H] (E : Bridge B S C)
    (hi : ∀ s ∈ S, s⁻¹ ∈ S) (t T p b : ℕ) :
    ∃ b' N : ℕ, T < N ∧ Batch E t T p b b' N := by
  let l := (Finset.univ : Finset (Times C T p)).toList
  obtain ⟨b',n,hn⟩ := batch_list E hi (fun i : Times C T p => i.1.val) l t b
  let N := max n (T+1)
  refine ⟨b',N,lt_of_lt_of_le (Nat.lt_succ_self T) (le_max_right n (T+1)),?_⟩
  intro R hr F hF X _ Y f eligible t' h v hv
  apply (hn N (le_max_left _ _) R hr F hF X Y f eligible t' h v hv).restrict
  rintro x ⟨i,hx⟩
  exact ⟨i,by simp [l],hx⟩

end SolvableHyperfinite.Grid
