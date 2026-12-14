import SolvableProof.GridPaint

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}

/-- A time consists of centers with one subgroup and two prescribed colors.
Only the comparisons below are used when processing the time. -/
structure View (E : Bridge B S C) (K : Subgroup H) (N : ℕ)
    (f : X → Y) (eligible : X → Prop) where
  Z : X → Prop
  code : X → ℕ
  zr : Reads G f Z
  cr : Reads G f code
  er : Reads G f eligible
  detects : ∀ z w, code z = code w → f z = f w
  cross : ∀ x (s s' : S), eligible (s.val • x) →
    ∀ r ≤ N, ∀ d, B.W r d → ∀ a a' : H, C.W (2*N) a → C.W (2*N) a' →
    ∀ z z', Z z → Z z' → a.val • z = s.val • x →
    a'.val • z' = s'.val • (d • x) →
    code z = code z' ∧ ∃ v, C.W (r+1) v ∧ a'⁻¹*v*a ∈ K
  same : ∀ x (s : S) d, B.W N d → ∀ a a' : H, C.W (2*N) a → C.W (2*N) a' →
    ∀ z z', Z z → Z z' → a.val • z = s.val • x →
    a'.val • z' = s.val • (d • x) → code z = code z' → a'⁻¹*E.e s d*a ∈ K

namespace View

variable (V : View E K N f eligible)

/-- Local agreement of the period subgroups along all relevant translates. -/
def Valid (t t' : ℕ) (h : Finset G) (r : ℕ) :=
  ∀ᶠ W : Finset G in atTop, ∀ x, Good B f t t' h W x →
    ∀ (s : S) d, B.W r d → ∀ a, C.W (2*N) a →
    ∀ z, V.Z z → a.val • z = s.val • d • x → Compatible E K (B.K f t W x) s

def centered (x : X) := ∃ a, C.W N a ∧ ∃ z, V.Z z ∧ a.val • z = x

variable (L : Lens E K t b) (A : X → Prop)

def occurrence (β : Parity D) (x : X) (a : H) (c : Coord (Axis D)) : Prop :=
  let z := a.val⁻¹ • x
  C.W (2*N) a ∧ V.Z z ∧ eligible x ∧ parity c = β ∧
    Wall B A (B.count b) L.side (L.ψ E.base) c (L.φ a).toAdd x

def present (β : Parity D) (x : X) := ∃ a c, V.occurrence L A β x a c

def ticket (β : Parity D) (x : X) (a : H) :=
  V.Z (a.val⁻¹ • x) ∧ eligible x ∧ ∃ c, parity c = β ∧
    Wall B A (B.count b) L.side (L.ψ E.base) c (L.φ a).toAdd x

theorem ticket_r (hA : Reads G f A) (β : Parity D) (a : H) :
    Reads G f (fun x => V.ticket L A β x a) :=
  (V.zr.move a.val⁻¹).prop (V.er.prop
    ((reads_wall B (B.count b) L.side (L.ψ E.base) hA).comp
      (fun wall => ∃ c, parity c = β ∧ wall c (L.φ a).toAdd)) And) And

theorem present_iff (β : Parity D) (x : X) :
    V.present L A β x ↔ ∃ a : C.F (2*N), V.ticket L A β x a.val := by
  constructor
  · rintro ⟨a,c,ha,hz,he,hc,hw⟩
    exact ⟨⟨a,C.mem.mpr ha⟩,hz,he,c,hc,hw⟩
  · rintro ⟨a,hz,he,c,hc,hw⟩
    exact ⟨a.val,c,C.mem.mp a.property,hz,he,hc,hw⟩

theorem avoid {β : Parity D} {x : X} (h : V.present L A β x) : ¬ A x := by
  obtain ⟨a,c,_,_,_,_,hw⟩ := h
  exact hw.1

theorem patch {F : Finset G} (hF : ∀ a, C.W (2*N) a → a.val ∈ F)
    (hA : Reads G f A) (β : Parity D) :
    ∃ q : Patch f S F, ∀ x, q.supp x ↔ V.present L A β x := by
  haveI : Nonempty ↥(C.F (2*N)) := ⟨⟨1,C.mem.mpr (word_one _ _)⟩⟩
  let a (d : C.F (2*N)) := d.val.val⁻¹
  let W (x : X) (d : C.F (2*N)) := V.ticket L A β x d.val
  have he (x : X) (s : G) (hs : s ∈ S) (d e : C.F (2*N)) (hd : W x d)
      (he : W (s • x) e) : f (a d • x) = f (a e • s • x) := by
    have h := V.cross x E.base ⟨s,hs⟩ (by simpa using hd.2.1)
      0 (Nat.zero_le _) 1 (word_one _ _) d.val e.val (C.mem.mp d.property)
      (C.mem.mp e.property) _ _ hd.1 he.1 (by simp) (by simp)
    exact V.detects _ _ h.1
  obtain ⟨q,hq⟩ := Patch.of_choices a (fun d => hF d.val⁻¹ (C.inverse (C.mem.mp d.property)))
    W (fun i => V.ticket_r L A hA β i.val) he
  exact ⟨q,fun x => (hq x).trans (V.present_iff L A β x).symm⟩

theorem occurrence_r (hA : Reads G f A) (β : Parity D) (a : H) :
    Reads G f (fun x => (V.code (a.val⁻¹ • x), V.occurrence L A β x a)) := by
  have hr := (V.cr.move a.val⁻¹).pair (((V.zr.move a.val⁻¹).pair V.er).pair
    (reads_wall B (B.count b) L.side (L.ψ E.base) hA))
  exact hr.comp (fun d => (d.1,fun c => C.W (2*N) a ∧ d.2.1.1 ∧ d.2.1.2 ∧
    parity c = β ∧ d.2.2 c (L.φ a).toAdd))

theorem at_cube {β : Parity D} {x : X} {a : H} {c : Coord (Axis D)}
    (h : V.occurrence L A β x a c) : InCube L.side L.margin c (L.φ a).toAdd :=
  cube_extend h.2.2.2.2.near (fun d hd => L.small _ (E.word E.base hd))

end View
end SolvableHyperfinite.Grid
