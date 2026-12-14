import SolvableProof.Room

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log

variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}
variable {K : Key}

/-- No initial query at these nearby translates has opened by the common date. -/
def Early (D : Log G X) (K : Key) (a s : G) (x : X) (b : ℕ) :=
  ∀ r : ℤ, |r| ≤ 10 → ∀ t ≤ b, ¬D.Initial K (s^r • a • x) t

structure Sync (D : Log G X) (K : Key) (a s : G) (x y : X) (b : ℕ) : Prop where
  room : D.Room K a s
  base : K.n ≤ b
  mult : K.l ∣ b
  op : D.Opening K.N x b
  pass : D.P K.N x y
  left : D.Early K a s x b
  right : D.Early K a s y b

def Seen (D : Log G X) (K : Key) (x : X) (b h v : ℕ) :=
  h ≤ v ∧ (v = 0 ∨ (b ≤ v ∧ D.Reach K.N x v ∧ (h = 0 → K.l ∣ v)))

variable {a s : G} {r : ℤ} {b : ℕ}

theorem Sync.test (S : D.Sync K a s x y b) (hv : D.Seen K x b h u)
    (hr : |r| ≤ 10*((u:ℤ)+1)) (ht : u < t) :
    D.Ask K (s^r • a • x) h t ↔ D.Ask K (s^r • a • y) h t := by
  obtain ⟨hle,hz|⟨hl,hx,hd⟩⟩ := hv
  · have h0 : h = 0 := by omega
    rw [Ask, Ask, if_pos h0, if_pos h0]
    by_cases hb : b < t
    · exact S.room.initial S.base (by omega) S.pass (.start S.op) S.mult hb
    exact iff_of_false (S.left r (by omega) t (by omega)) (S.right r (by omega) t (by omega))
  · have hu := S.base.trans hl
    by_cases he : h = 0
    · rw [Ask,Ask,if_pos he,if_pos he]
      exact S.room.initial hu hr S.pass hx (hd he) ht
    rw [Ask,Ask,if_neg he,if_neg he]
    have ha := S.room.agree hu hle (r := r) (by omega) (S.pass.1 _ hx _ ht)
    exact ⟨ha.hit,ha.symm.hit⟩

theorem Sync.grow (S : D.Sync K a s x y b) (hv : D.Seen K x b h u)
    (hr : |r| ≤ 10*((u:ℤ)+1)) (ht : u < t) (ha : D.Ask K (s^r • a • x) h t) :
    D.Seen K x b t t ∧ D.Seen K x b h t := by
  have hd : h = 0 → K.l ∣ t := by
    intro e
    rw [Ask,if_pos e] at ha
    exact ha.1.2.1
  have h₁ : b < t ∧ D.Reach K.N x t := by
    obtain ⟨hle,hz|⟨hl,hx,_⟩⟩ := hv
    · have hb : b < t := by
        by_contra! hh
        rw [Ask,if_pos (show h = 0 by omega)] at ha
        exact S.left r (by omega) t hh ha
      exact ⟨hb,.renew (.start S.op) hb (S.room.update S.base (by omega) (by omega) ha)⟩
    · exact ⟨by omega,.renew hx ht (S.room.update (S.base.trans hl) hle hr ha)⟩
  exact ⟨⟨le_rfl,Or.inr ⟨h₁.1.le,h₁.2,by intro; omega⟩⟩,
    ⟨hv.1.trans ht.le,Or.inr ⟨h₁.1.le,h₁.2,hd⟩⟩⟩

def Sync.access (S : D.Sync K a s x y b) :
    Clock.Access (D.field K s (a • x)) (D.field K s (a • y)) where
  seen := D.Seen K x b
  start := ⟨le_rfl,Or.inl rfl⟩
  test := S.test
  grow := S.grow

theorem Sync.available (S : D.Sync K a s x y b) :
    Clock.Available S.access (D.table K s (a • x)) (D.table K s (a • y)) := by
  intro h t hv ht _ r hr
  by_cases hh : h = 0
  · simp only [table,glyph,dif_pos hh]
  · obtain ⟨hl,hx,_⟩ := hv.2.resolve_left hh
    exact (glyph_eq K.pos hh).mpr
      (S.room.agree (S.base.trans hl) le_rfl hr (S.pass.1 h hx t ht))

theorem Sync.same (S : D.Sync K a s x y b) (hx : D.Recurs x) :
    D.read K (a • x) = D.read K (a • y) ∧ D.paint K s (a • x) = D.paint K s (a • y) := by
  have he := Clock.transfer S.access ((hx.shift a).fair K s) S.available
  rw [reading_root,reading_root] at he
  exact he

end Log
end SolvableHyperfinite
