import SolvableProof.Jobs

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

def stick {t : X → ℕ} (ht : Measurable t)
    (F : ℕ → Cell D.toAmbient) : Cell D.toAmbient where
  rel x y := t x = t y ∧ F (t x) x y
  br := (BM.eq (ht.comp measurable_fst) (ht.comp measurable_snd)).conj
    (BM.index (r := fun z : X × X => fun i => F i z.1 z.2) (ht.comp measurable_fst)
      fun i => (F i).br)
  ambient _ _ h := (F _).ambient h.2
  rev _ _ h := ⟨h.1.symm,by rw [← h.1]; exact (F _).rev h.2⟩
  join _ _ _ h k := ⟨h.1.trans k.1,(F _).join h.2 (by rw [h.1]; exact k.2)⟩

namespace Layer
variable {t : X → ℕ} (ht : Measurable t) (F : ℕ → Layer D n)

def paste {t : X → ℕ} (ht : Measurable t) (F : ℕ → Layer D n) : Layer D n where
  F := ⟨fun i => stick (D := D) ht fun k => (F k).F.atI i⟩
  cert x g y := t x = t y ∧ (F (t x)).cert x g y
  occurs x g y h := by
    obtain ⟨i,hi⟩ := (F _).occurs h.2
    exact ⟨i,h.1,hi⟩
  enough i x y h := by
    obtain ⟨g,hg⟩ := (F (t x)).enough i h.2
    exact ⟨g,h.1,hg⟩
  goes _ _ _ h := (F _).goes h.2

theorem paste_dom : (paste ht F).F.dom x ↔ (F (t x)).F.dom x :=
  ⟨fun ⟨i,h⟩ => ⟨i,h.2⟩,fun ⟨i,h⟩ => ⟨i,rfl,h⟩⟩

theorem paste_test (h : (paste ht F).F.test x y) :
    t x = t y ∧ (F (t x)).F.test x y := by
  rcases h with rfl|⟨i,h⟩
  · exact ⟨rfl,Or.inl rfl⟩
  · exact ⟨h.1,Or.inr ⟨i,h.2⟩⟩

theorem paste_control (hb : ∀ p x, ∃ b, ∀ y, H.ball p x y → t y ≤ b)
    (hc : ∀ p, H.Controls (F p).F.test) :
    H.Controls (paste ht F).F.test := by
  intro x p
  obtain ⟨b,hb⟩ := hb p x
  choose a ha using fun i => hc i x p
  refine ⟨(Finset.range (b+1)).sup a,?_⟩
  intro y z h e
  have hl := Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hb _ h)))
  exact H.up hl (ha (t y) h (paste_test ht F e).2)

def two (he : m = 2*n) : Fin m ≃ Bool × Fin n :=
  (Fintype.equivFinOfCardEq (by simp [he])).symm

variable {r : X → Bool}

def split (he : m = 2*n) (hr : Measurable r) (L : Layer D n) : Layer D m where
  F := ⟨fun i => (L.F.atI (two he i).2).cut (BM.code hr (two he i).1)⟩
  cert x g y := r x = r y ∧ L.cert x g y
  occurs x g y h := by
    obtain ⟨i,hi⟩ := L.occurs h.2
    refine ⟨(two he).symm (r x,i),?_⟩
    simp only [Equiv.apply_symm_apply]
    exact ⟨rfl,h.1.symm,hi⟩
  enough i x y h := by
    obtain ⟨g,hg⟩ := L.enough (two he i).2 h.2.2
    exact ⟨g,h.1.trans h.2.1.symm,hg⟩
  goes _ _ _ h := L.goes h.2

theorem split_dom (he : m = 2*n) (hr : Measurable r) (L : Layer D n) :
    (split he hr L).F.dom x ↔ L.F.dom x := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,h.2.2⟩
  · rintro ⟨i,h⟩
    refine ⟨(two he).symm (r x,i),?_⟩
    simp only [split,Equiv.apply_symm_apply]
    exact ⟨rfl,rfl,h⟩

theorem split_test (he : m = 2*n) (hr : Measurable r) (L : Layer D n)
    (h : (split he hr L).F.test x y) : r x = r y ∧ L.F.test x y := by
  rcases h with rfl|⟨i,h⟩
  · exact ⟨rfl,Or.inl rfl⟩
  · exact ⟨h.1.trans h.2.1.symm,Or.inr ⟨_,h.2.2⟩⟩

end Layer

end Merge

end Sys
end SolvableHyperfinite
