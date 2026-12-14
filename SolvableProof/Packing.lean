import SolvableProof.Centers
import MetabelianProof.PaletteScale

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SolvableHyperfinite.Packing

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open PaletteWord PaletteBox PaletteScale
open scoped Pointwise
universe u v w
variable {G : Type u} {X : Type v} [Group G] [Countable G] [MulAction G X]
  (A : Subgroup G) [IsMulCommutative A] (L : ProperIntegerLength G) (S : Finset G)

def moves (R u : ℕ) : Finset G := by
  classical
  exact ambient A L R u * S * ambient A L R u

theorem moves_mem {R u : ℕ} {g : G} :
    g ∈ moves A L S R u ↔
      ∃ (a b s : G), a ∈ ambient A L R u ∧ b ∈ ambient A L R u ∧ s ∈ S ∧ b*s*a = g := by
  classical
  constructor
  · intro h
    obtain ⟨t,ht,a,ha,rfl⟩ := Finset.mem_mul.mp h
    obtain ⟨b,hb,s,hs,rfl⟩ := Finset.mem_mul.mp ht
    exact ⟨a,b,s,ha,hb,hs,rfl⟩
  · rintro ⟨a,b,s,ha,hb,hs,rfl⟩
    exact Finset.mem_mul.mpr ⟨b*s,Finset.mem_mul.mpr ⟨b,hb,s,hs,rfl⟩,a,ha,rfl⟩

theorem moves_inv (hS : ∀ s ∈ S, s⁻¹ ∈ S) {R u : ℕ} {g : G}
    (hg : g ∈ moves A L S R u) : g⁻¹ ∈ moves A L S R u := by
  obtain ⟨a,b,s,ha,hb,hs,rfl⟩ := (moves_mem A L S).mp hg
  exact (moves_mem A L S).mpr ⟨b⁻¹,a⁻¹,s⁻¹,ambient_inv A L hb,ambient_inv A L ha,hS s hs,
    by simp [mul_assoc]⟩

theorem moves_card (R u : ℕ) :
    (moves A L S R u).card ≤ S.card * (2*u+1)^(2*(PaletteWord.generators A L R).card) := by
  classical
  let B := ambient A L R u
  let d := (PaletteWord.generators A L R).card
  let k := (2*u+1)^d
  have hB : B.card ≤ k := ambient_card A L R u
  calc
    (moves A L S R u).card ≤ (B*S).card * B.card := Finset.card_mul_le
    _ ≤ (B.card*S.card) * B.card :=
      Nat.mul_le_mul_right _ Finset.card_mul_le
    _ ≤ (k*S.card) * k := Nat.mul_le_mul (Nat.mul_le_mul_right _ hB) hB
    _ = S.card*(2*u+1)^(2*d) := by
      rw [mul_comm 2 d, pow_mul]
      simp only [pow_two,k]
      ac_rfl

def enumeration (R u : ℕ) : Fin (moves A L S R u).card ≃ ↥(moves A L S R u) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (moves A L S R u))).symm

/-- A single finite set of possible corrections works simultaneously for all
finite observations, with any prescribed additional finite list of tests. -/
def HasColor (R m p : ℕ) : Prop :=
  ∃ E : Finset G, (∀ e ∈ E, e ∈ A) ∧
    ∀ (X : Type v) [MulAction G X] (Y : Type w) [Finite Y] (f : X → Y) (W : Finset G),
    ∃ q : X → Fin p, Reads G f q ∧
      ∀ x : X, ∀ g ∈ moves A L S R m, q x = q (g • x) →
        ∃ e ∈ E, ∀ a ∈ W, f (a • g • x) = f (a • e • x)

theorem colors_mono {R m p p' : ℕ} (hp : p ≤ p') :
    HasColor.{u,v,w} A L S R m p → HasColor.{u,v,w} A L S R m p' := by
  rintro ⟨E,hE,h⟩
  refine ⟨E,hE,?_⟩
  intro X _ Y _ f W
  obtain ⟨q,hq,ht⟩ := h X Y f W
  exact ⟨_,hq.comp (Fin.castLE hp),fun x g hg he =>
    ht x g hg (Fin.ext (congrArg (fun z : Fin p' => z.val) he))⟩

theorem colors_start (hS : ∀ s ∈ S, s⁻¹ ∈ S) (R m : ℕ) :
    HasColor.{u,v,w} A L S R m ((moves A L S R m).card+1) := by
  classical
  refine ⟨{1},by simp,?_⟩
  intro X _ Y _ f W
  have h := reads_pi (u := fun x (a : W) => f (a.val • x))
    (fun a => (reads_id G f).move a.val)
  obtain ⟨q,hq,ht⟩ := reads_greedy_colors _ (fun _ => moves_inv A L S hS (R := R) (u := m)) h
  refine ⟨q,hq,fun x g hg he => ⟨1,by simp,fun a ha => ?_⟩⟩
  simpa using (congrFun (ht x g hg he) ⟨a,ha⟩).symm

variable [A.Normal]

private theorem centers_card {R T u p : ℕ}
    (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T)
    {c : X → X} (hc : ∀ x, moveRel (ambient A L T (2*u) : Set G) x (c x))
    (q : X → Fin p)
    (hSep : ∀ x y, moveRel (ambient A L T (2*u) : Set G) (c x) (c y) → q (c x) = q (c y))
    (x : X) :
    (seenColors (q (c x)) (fun i => q (c ((enumeration A L S R u i).val • x)))).card
      ≤ S.card * 4^(PaletteWord.generators A L T).card := by
  classical
  let near (s : G) : Finset X :=
    ((ambient A L T (4*u)).image (fun g => g • (s • x))).filter (fun y => y ∈ Set.range c)
  let names (s : G) := (near s).image q
  have hnear (s : G) : (names s).card ≤ 4^(PaletteWord.generators A L T).card := by
    apply image_card_of_sep
    intro D hD hi
    apply card_of_separated A L T u (s • x)
    · intro y hy
      obtain ⟨hy',_⟩ := Finset.mem_filter.mp (hD hy)
      exact Finset.mem_image.mp hy'
    · intro y hy z hz h
      apply hi hy hz
      obtain ⟨v,rfl⟩ := (Finset.mem_filter.mp (hD hy)).2
      obtain ⟨w,rfl⟩ := (Finset.mem_filter.mp (hD hz)).2
      exact hSep v w h
  let all := S.biUnion names
  have hAll : all.card ≤ S.card * 4^(PaletteWord.generators A L T).card := by
    calc
      _ ≤ ∑ s ∈ S, (names s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S, 4^(PaletteWord.generators A L T).card :=
        Finset.sum_le_sum fun s _ => hnear s
      _ = _ := by simp
  apply (Finset.card_le_card (t := all) ?_).trans hAll
  intro t ht
  obtain ⟨hne,hcol⟩ := Finset.mem_erase.mp ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hcol
  let g := (enumeration A L S R u i).val
  have hg : g ∈ moves A L S R u := (enumeration A L S R u i).property
  obtain ⟨a,b,s,ha,hb,hs,heq⟩ := (moves_mem A L S).mp hg
  have hRT : R ≤ T := (Nat.le_add_right _ _).trans (hT s hs)
  have hb' := ambient_generators_mono A L hRT hb
  have ha' := ambient_conj A L s (hT s hs) ha
  obtain ⟨d,hd,hdEq⟩ := hc (g • x)
  have hm : 2*u+u+u = 4*u := by omega
  have hmove : d*b*(s*a*s⁻¹) ∈ ambient A L T (4*u) := by
    rw [←hm]
    exact ambient_mul A L (ambient_mul A L hd hb') ha'
  refine Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_image.mpr ⟨c (g • x),?_,rfl⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨d*b*(s*a*s⁻¹),hmove,?_⟩,⟨_,rfl⟩⟩
  rw [←hdEq,←heq]
  simp [mul_smul,mul_assoc]

/-- Move to local centers, then reduce only the actually occurring neighbor colors. -/
theorem colors_step {R T u p : ℕ} (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T) :
    HasColor.{u,v,w} A L S T (4*u) p →
    HasColor.{u,v,w} A L S R u (paletteBound (S.card * 4^(generators A L T).card) p) := by
  classical
  rintro ⟨E,hE,h⟩
  let B := ambient A L T (2*u)
  have binv : ∀ b ∈ B, b⁻¹ ∈ B := fun _ => ambient_inv A L
  have bmem : ∀ b ∈ B, b ∈ A := fun _ => ambient_mem_subgroup A L
  refine ⟨B*E*B,?_,?_⟩
  · intro e he
    obtain ⟨t,ht,z,hz,rfl⟩ := Finset.mem_mul.mp he
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp ht
    exact A.mul_mem (A.mul_mem (bmem _ ha) (hE _ hb)) (bmem _ hz)
  intro X _ Y _ f W
  obtain ⟨q,hq,ht⟩ := h X Y f (W*B)
  obtain ⟨v,hv,hs⟩ := select_centers B q (ambient_one A L _ _) binv hq
  let c (x : X) := (v x).val • x
  have hc (x : X) : moveRel (B : Set G) x (c x) := ⟨_,(v x).property,rfl⟩
  have hq' : Reads G f (q ∘ c) := reads_shift (g := fun b : B => b.val) hv hq
  let s := fun i => (enumeration A L S R u i).val
  let d := S.card * 4^(generators A L T).card
  have hcard := centers_card A L S hT hc q hs
  refine ⟨_,reads_reduction s d hq',?_⟩
  intro x g hg he
  obtain ⟨i,hi⟩ := (enumeration A L S R u).surjective ⟨g,hg⟩
  have hh : s i = g := congrArg Subtype.val hi
  have he' : q (c x) = q (c (g • x)) := by
    have hr := reduceDistinct_preserves d (fun i x => s i • x) (q := q ∘ c) hcard i x
    rw [hh] at hr
    exact by_contra (fun hn => hr hn he)
  obtain ⟨a,b,s',ha,hb,hs',rfl⟩ := (moves_mem A L S).mp hg
  let y := (b*s'*a) • x
  let tx := (v x).val
  let ty := (v y).val
  have htx : tx ∈ B := (v x).property
  have hty : ty ∈ B := (v y).property
  have hRT : R ≤ T := (Nat.le_add_right _ _).trans (hT s' hs')
  have ha' := ambient_generators_mono A L hRT ha
  have hb' := ambient_generators_mono A L hRT hb
  let g' := (ty*b)*s'*(a*tx⁻¹)
  have hg' : g' ∈ moves A L S T (4*u) :=
    (moves_mem A L S).mpr ⟨a*tx⁻¹,ty*b,s',
      ambient_mono A L (by omega : u+2*u ≤ 4*u) (ambient_mul A L ha' (binv _ htx)),
      ambient_mono A L (by omega : 2*u+u ≤ 4*u) (ambient_mul A L hty hb'),hs',rfl⟩
  have hcy' : g' • c x = c y := by
    change g' • tx • x = ty • ((b*s'*a) • x)
    simp [g',mul_smul]
  have hrel := ht (c x) g' hg'
  rw [hcy'] at hrel
  obtain ⟨e,heE,heq⟩ := hrel he'
  refine ⟨ty⁻¹*e*tx,Finset.mul_mem_mul (Finset.mul_mem_mul (binv _ hty) heE) htx,?_⟩
  intro w hw
  have eq := heq (w*ty⁻¹) (Finset.mul_mem_mul hw (binv _ hty))
  change f ((w*ty⁻¹) • ty • y) = f ((w*ty⁻¹) • e • tx • x) at eq
  simpa only [y,mul_smul,inv_smul_smul] using eq

theorem hasColor_bounded
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (K step : ℕ) (hstep : 1 ≤ step)
    (hSlen : ∀ s ∈ S, 2*L.len s ≤ step)
    (hK : ∀ R, (generators A L R).card ≤ K^(R+1)) (R M : ℕ) :
    HasColor.{u,v,w} A L S R M (palette K step S.card R) := by
  classical
  let r (i : ℕ) := R+i*step
  let u (i : ℕ) := 4^i*M
  let p (i : ℕ) := palette K step S.card (r i)
  have pull (i : ℕ) : HasColor.{u,v,w} A L S (r i) (u i) (p i) →
      HasColor.{u,v,w} A L S R M (palette K step S.card R) := by
    induction i with
    | zero =>
      intro h
      simpa only [r,u,p,Nat.zero_mul,add_zero,pow_zero,one_mul] using h
    | succ i ih =>
      intro h
      apply ih
      have hr : r (i+1) = r i + step := by simp [r,add_mul,Nat.add_assoc]
      have hu : u (i+1) = 4*u i := by simp [u,pow_succ,mul_left_comm,mul_comm]
      have hT (s : G) (hs : s ∈ S) : r i + 2*L.len s ≤ r (i+1) := by
        rw [hr]
        exact Nat.add_le_add_left (hSlen s hs) _
      have hLower := colors_step A L S hT (show HasColor.{u,v,w} A L S (r (i+1)) (4*u i) (p (i+1)) by
        rwa [←hu])
      apply colors_mono A L S ?_ hLower
      have hcard := hK (r (i+1))
      rw [hr] at hcard
      simpa only [p,hr,Nat.add_assoc] using palette_step (S := S.card) hcard
  let i := M
  have hi : i ≤ r i := by
    have hmul := Nat.mul_le_mul_left i hstep
    simp only [mul_one] at hmul
    exact hmul.trans (Nat.le_add_left _ _)
  have hMi : M ≤ (2 : ℕ)^i := (Nat.lt_two_pow_self : M < 2^M).le
  have hcard := palette_start (S:=S.card) (step:=step) (hK (r i)) hi hMi
  apply pull i
  apply colors_mono A L S _ (colors_start A L S hS (r i) (u i))
  rw [Nat.add_comm]
  exact (Nat.add_le_add_left (moves_card A L S (r i) (u i)) 1).trans hcard
end SolvableHyperfinite.Packing
