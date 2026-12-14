import SolvableProof.Bounds
import SolvableProof.Part

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

/-- Regular exhaustion on the classes that it captures. -/
structure Tower (D : Sys G X) where
  row : ℕ → Part D.toAmbient
  mono : ∀ ⦃n m⦄, n ≤ m → (row n).nest (row m)
  bound : ∀ ⦃n x y⦄, row n x y → D.U n x y

def Tower.captures {D : Sys G X} (F : Tower D) (x : X) :=
  ∀ y, D.E x y → ∃ n, F.row n x y

def Small (D : Sys G X) (P : X → Prop) :=
  ∃ F : Tower D, ∀ x, P x → F.captures x

def Regular (D : Sys G X) := D.Small (fun _ => True)
def Inv (D : Sys G X) (P : X → Prop) := ∀ ⦃x y⦄, D.E x y → P x → P y

def Limited (D : Sys G X) (R : PairRel X) :=
  ∀ x, ∃ n, ∀ y, R x y → D.U n x y

variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}

theorem Tower.inv (F : Tower D) : D.Inv F.captures := by
  intro x y e h z k
  obtain ⟨n,hn⟩ := h _ e
  obtain ⟨m,hm⟩ := h _ (e.join k)
  exact ⟨max n m,(F.row _).join ((F.row _).rev (F.mono (le_max_left _ _) hn))
    (F.mono (le_max_right _ _) hm)⟩

theorem Inv.iff (h : D.Inv P) (e : D.E x y) : P x ↔ P y := ⟨h e,h e.rev⟩

theorem Inv.neg (h : D.Inv P) : D.Inv (fun x => ¬P x) := fun _ _ e => mt (h e.rev)

theorem Tower.bm (F : Tower D) : BM F.captures :=
  D.toAmbient.forall_of (p := D.E) (q := fun x y => ∃ n, F.row n x y)
    measurable_id (fun _ _ h => h.ambient)
    (fun _ hf => D.br_e.pull measurable_id hf)
    (fun _ hf => BM.ex fun n => (F.row n).br.pull measurable_id hf)

def Tower.empty (D : Sys G X) : Tower D where
  row _ := Part.diag _
  mono _ _ _ := Part.nest.refl _
  bound n x y h := by
    change x = y at h
    rw [h]
    exact .refl _ _ _

theorem Small.empty (D : Sys G X) : D.Small (fun _ => False) :=
  ⟨.empty D,fun _ h => h.elim⟩

theorem Small.sub (hp : D.Small P) (h : ∀ x, Q x → P x) : D.Small Q := by
  obtain ⟨F,hp⟩ := hp
  exact ⟨F,fun x hx => hp x (h x hx)⟩

theorem Small.hull (hp : D.Small P) :
    ∃ Q, BM Q ∧ D.Inv Q ∧ D.Small Q ∧ ∀ x, P x → Q x := by
  obtain ⟨F,h⟩ := hp
  exact ⟨_,F.bm,F.inv,⟨F,fun _ e => e⟩,h⟩

variable {R : Part D.toAmbient}

def fits (D : Sys G X) (R : Part D.toAmbient) (m : ℕ) (x : X) :=
  ∀ y, R x y → ∀ z, R x z → D.U m y z

theorem fits.move (hf : D.fits R m x) (h : R x y) : D.fits R m y :=
  fun _ hz _ hw => hf _ (R.join h hz) _ (R.join h hw)

theorem fits.mono (hf : D.fits R n x) (h : n ≤ m) : D.fits R m x :=
  fun _ hz _ hw => (hf _ hz _ hw).mono h

theorem bm_fits (R : Part D.toAmbient) (m : ℕ) : BM (D.fits R m) :=
  R.bm_all (p := fun x y => ∀ z, R x z → D.U m y z) measurable_id
    (fun _ hy => R.bm_all (p := fun _ z => D.U m _ z) measurable_id
      (fun _ hz => (D.br_u m).pull hy hz))

theorem Limited.fits {R : Part D.toAmbient} (h : D.Limited R.rel) (x) :
    ∃ n, D.fits R n x := by
  obtain ⟨n,hn⟩ := h x
  exact ⟨n+n, fun _ hy _ hz => (hn _ hy).rev.join (hn _ hz)⟩

/-- At a fixed radius take the union of all nested tail classes that fit. -/
def clip (D : Sys G X) (R : ℕ → Part D.toAmbient) (m : ℕ) : Part D.toAmbient where
  rel x y := x = y ∨ ∃ k, Part.tail R k x y ∧ D.fits (Part.tail R k) m x
  br := BR.diag.disj (BM.ex fun k => (Part.tail R k).br.conj
    ((bm_fits (Part.tail R k) m).pull measurable_fst))
  ambient x y h := by
    rcases h with rfl|⟨k,h,_⟩
    · exact D.refl
    · exact (Part.tail R k).ambient h
  equiv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro x y (rfl|⟨k,h,hf⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k,(Part.tail R k).rev h,hf.move h⟩
    · intro x y z h k
      rcases h with rfl|⟨i,h,hf⟩
      · exact k
      rcases k with rfl|⟨j,k,hg⟩
      · exact Or.inr ⟨i,h,hf⟩
      rcases le_total i j with hl|hl
      · have h' := Part.tail_mono R hl h
        exact Or.inr ⟨j,(Part.tail R j).join h' k,hg.move ((Part.tail R j).rev h')⟩
      · exact Or.inr ⟨i,(Part.tail R i).join h (Part.tail_mono R hl k),hf⟩

def clipTower (D : Sys G X) (R : ℕ → Part D.toAmbient) : Tower D where
  row := D.clip R
  mono _ _ h _ _ hxy := by
    rcases hxy with e|⟨k,hk,hf⟩
    · exact Or.inl e
    · exact Or.inr ⟨k,hk,hf.mono h⟩
  bound m x y h := by
    rcases h with rfl|⟨k,hk,hf⟩
    · exact .refl _ _ _
    · exact hf _ ((Part.tail R k).refl x) _ hk

theorem small_approx (R : ℕ → Part D.toAmbient) (hb : ∀ n, D.Limited (R n).rel)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ k, ∀ n ≥ k, R n x y) :
    D.Small P := by
  refine ⟨D.clipTower R,?_⟩
  intro x hx y hy
  obtain ⟨k,hk⟩ := hc _ hx _ hy
  obtain ⟨n,hf⟩ := (hb k).fits x
  exact ⟨n,Or.inr ⟨k,hk,fun z h w g => hf z (h _ le_rfl) w (g _ le_rfl)⟩⟩

end Sys
end SolvableHyperfinite
