import SolvableProof.GridPaths

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite PaletteWord Filter LocalHirschHyperfinite Alphabet
open scoped Classical Pointwise IsMulCommutative

variable {X D : Type*} [CommGroup D] [MulAction D X] (B : Alphabet D)

/-- A word of at most n steps in A, retaining the actual group displacement. -/
def Route (A : X → Prop) : ℕ → X → D → Prop
  | 0 => fun x d => A x ∧ d = 1
  | n+1 => fun x d => A x ∧ (d = 1 ∨
      ∃ a : D, B.W 1 a ∧ ∃ b : D, Route A n (a • x) b ∧ b*a = d)

namespace Route

variable {B} {A : X → Prop} {n : ℕ} {x y : X} {d a : D}

theorem start (h : Route B A n x d) : A x := by cases n <;> exact h.1

theorem refl (h : A x) : Route B A n x 1 := by
  cases n
  · exact ⟨h,rfl⟩
  · exact ⟨h,Or.inl rfl⟩

theorem extend (hx : A x) (ha : B.W 1 a) (h : Route B A n (a • x) d) :
    Route B A (n+1) x (d*a) := ⟨hx,Or.inr ⟨a,ha,d,h,rfl⟩⟩

theorem word (h : Route B A n x d) : B.W n d := by
  induction n generalizing x d with
  | zero => rw [h.2]; exact word_one _ _
  | succ n ih =>
    rcases h.2 with e|⟨a,ha,b,hb,rfl⟩
    · rw [e]; exact word_one _ _
    · exact word_mul (ih hb) ha

theorem last (h : Route B A n x d) : A (d • x) := by
  induction n generalizing x d with
  | zero => rw [h.2,one_smul]; exact h.1
  | succ n ih =>
    rcases h.2 with e|⟨a,ha,b,hb,rfl⟩
    · rw [e,one_smul]; exact h.1
    · rw [mul_smul]; exact ih hb

theorem restrict (h : Route B A n x d) {A' : X → Prop}
    (he : ∀ a, B.W n a → A (a • x) → A' (a • y)) : Route B A' n y d := by
  induction n generalizing x y d with
  | zero => exact ⟨by simpa using he 1 (word_one _ _) (by simpa using h.1),h.2⟩
  | succ n ih =>
    refine ⟨by simpa using he 1 (word_one _ _) (by simpa using h.1),?_⟩
    rcases h.2 with e|⟨a,ha,b,hb,rfl⟩
    · exact Or.inl e
    · refine Or.inr ⟨a,ha,b,ih hb ?_,rfl⟩
      intro v hv
      simpa only [mul_smul] using he (v*a) (word_mul hv ha)

variable [Countable D] {P : Subgroup D} {u v : D ⧸ P} {E : Set (D ⧸ P)}

theorem project (h : Route B A n x d)
    (he : ∀ a, B.W n a → A (a • x) → proj P a * u ∈ E) :
    (B.meter P).comp 1 E u (proj P d * u) := by
  let M := B.meter P
  induction n generalizing x d u with
  | zero =>
    rw [h.2,map_one,one_mul]
    exact M.comp_refl (by simpa using he 1 (word_one _ _) (by simpa using h.1))
  | succ n ih =>
    have hu : u ∈ E := by simpa using he 1 (word_one _ _) (by simpa using h.1)
    rcases h.2 with e|⟨a,ha,b,hb,rfl⟩
    · rw [e,map_one,one_mul]; exact M.comp_refl hu
    · have ht : M.comp 1 E (proj P a * u) (proj P b * (proj P a * u)) := by
        apply ih hb
        intro w hw
        simpa only [map_mul,mul_assoc,mul_smul] using he (w*a) (word_mul hw ha)
      rw [map_mul,mul_assoc]
      exact M.comp_trans (M.comp_single hu (M.comp_start ht)
        (B.near_iff.mpr ⟨a,ha,rfl⟩)) ht

theorem lift {U : Set (D ⧸ P)} (h : Search ((B.meter P).near 1) (· ∈ E) (· ∈ U) n u)
    (he : ∀ a, B.W n a → proj P a * u ∈ E → A (a • x)) :
    ∃ d, Route B A n x d ∧ proj P d * u ∈ U := by
  induction n generalizing u x with
  | zero =>
    have hx : A x := by simpa using he 1 (word_one _ _) (by simpa using h.1)
    exact ⟨1,refl hx,by simpa using h.2⟩
  | succ n ih =>
    have hx : A x := by simpa using he 1 (word_one _ _) (by simpa using h.1)
    rcases h.2 with hu|⟨z,hz,hs⟩
    · exact ⟨1,refl hx,by simpa using hu⟩
    · obtain ⟨a,ha,rfl⟩ := B.near_iff.mp hz
      obtain ⟨b,hb,hu⟩ := ih (x := a • x) hs (fun w hw => by
        simpa only [map_mul,mul_assoc,mul_smul] using he (w*a) (word_mul hw ha))
      exact ⟨b*a,extend hx ha hb,by simpa only [map_mul,mul_assoc] using hu⟩

/-- Collapse a path whenever all vertices of its component have bounded
displacements modulo the period subgroup. -/
theorem shorten {b k : ℕ} (h : Route B A n x d)
    (he : ∀ a, B.W n a → A (a • x) → proj P a * u ∈ E)
    (he' : ∀ a, B.W k a → proj P a * u ∈ E → A (a • x))
    (hb : ∀ z, (B.meter P).comp 1 E u z → (B.meter P).near b u z)
    (hk : B.count b ≤ k) :
    ∃ e, Route B A k x e ∧ proj P e = proj P d := by
  have hs := B.short (U := {proj P d * u}) (project h he) (by simp) hb hk
  obtain ⟨e,he,heq⟩ := lift hs he'
  exact ⟨e,he,mul_right_cancel (show proj P e * u = proj P d * u from heq)⟩
end Route

variable {G Y : Type*} [Group G] [MulAction G X] {D' : Subgroup G} [IsMulCommutative D']
  {f : X → Y}

theorem reads_route [Countable G] (B : Alphabet D') {A : X → Prop} (ha : Reads G f A) (n : ℕ) :
    Reads G f (Route B A n) := by
  have h := reads_pi (u := fun x (g : B.F n) => A (g.val.val • x))
    (fun g => ha.move _)
  refine reads_lift h ?_
  intro x y he
  have hxy (a : D') (hw : B.W n a) : A (a • x) = A (a • y) := congrFun he ⟨a,B.mem.mpr hw⟩
  exact funext fun d => propext ⟨fun hx => hx.restrict (fun a hw => (hxy a hw).mp),
    fun hy => hy.restrict (fun a hw => (hxy a hw).mpr)⟩

end SolvableHyperfinite.Grid
