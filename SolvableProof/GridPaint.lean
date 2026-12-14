import SolvableProof.GridLens

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite PaletteWord LocalHirschHyperfinite Alphabet Filter
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D : Subgroup G} [IsMulCommutative D]
  {B : Alphabet D} {f : X → Y} {S L : Finset G}

/-- One exceptional family. The move is used only on the indicated support. -/
structure Patch (f : X → Y) (S L : Finset G) where
  supp : X → Prop
  rep : X → G
  sr : Reads G f supp
  rr : Reads G f rep
  inList : ∀ x, supp x → rep x ∈ L
  same : ∀ x s, s ∈ S → supp x → supp (s • x) →
    f (rep x • x) = f (rep (s • x) • s • x)

namespace Patch

def empty (f : X → Y) (S L : Finset G) : Patch f S L where
  supp := fun _ => False
  rep := fun _ => 1
  sr := reads_const _ _ _
  rr := reads_const _ _ _
  inList := fun _ h => h.elim
  same := fun _ _ _ h => h.elim

variable (p : Patch f S L)

def shadow (x : X) := ∃ s : S, p.supp (s.val • x)

theorem shadow_r : Reads G f p.shadow :=
  reads_ex (u := fun x (s : S) => p.supp (s.val • x)) (fun s => p.sr.move s.val)

def widen {L' : Finset G} (h : L ⊆ L') : Patch f S L' :=
  {p with inList := fun x hx => h (p.inList x hx)}

def add (q : Patch f S L) (h₁ : 1 ∈ S) (hi : ∀ g ∈ S, g⁻¹ ∈ S)
    (ha : ∀ x, q.supp x → ¬ p.shadow x) : Patch f S L where
  supp := fun x => p.supp x ∨ q.supp x
  rep := fun x => if p.supp x then p.rep x else q.rep x
  sr := p.sr.prop q.sr Or
  rr := Reads.by_cases p.sr p.rr q.rr
  inList := by
    intro x hx
    by_cases h : p.supp x
    · simpa only [if_pos h] using p.inList x h
    · simpa only [if_neg h] using q.inList x (hx.resolve_left h)
  same := by
    have dis (x : X) (h : q.supp x) : ¬ p.supp x :=
      fun he => ha x h ⟨⟨1,h₁⟩,by simpa using he⟩
    rintro x s hs (hx|hx) (hy|hy)
    · simpa only [if_pos hx,if_pos hy] using p.same x s hs hx hy
    · exact (ha _ hy ⟨⟨s⁻¹,hi s hs⟩,by simpa using hx⟩).elim
    · exact (ha _ hx ⟨⟨s,hs⟩,hy⟩).elim
    · simpa only [if_neg (dis _ hx),if_neg (dis _ hy)] using q.same x s hs hx hy

/-- Selecting a representative from finite witnesses is a local operation. -/
theorem of_choices {I : Type*} [Finite I] [Nonempty I] (a : I → G)
    (hL : ∀ i, a i ∈ L) (V : X → I → Prop)
    (hv : ∀ i, Reads G f (fun x => V x i))
    (hs : ∀ x s, s ∈ S → ∀ i j, V x i → V (s • x) j →
      f (a i • x) = f (a j • s • x)) :
    ∃ q : Patch f S L, ∀ x, q.supp x ↔ ∃ i, V x i := by
  have hV := reads_ex hv
  obtain ⟨u,hu,hw⟩ := reads_choose (p := fun x i => (∃ j, V x j) → V x i)
    (fun i => hV.prop (hv i) (fun b c => b → c)) (by
      intro x
      by_cases h : ∃ i, V x i
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      · exact ⟨Classical.arbitrary I,fun he => (h he).elim⟩)
  exact ⟨⟨fun x => ∃ i, V x i,fun x => a (u x),hV,hu.comp a,fun x _ => hL _,
    fun x s h hx hy => hs x s h _ _ (hw x hx) (hw _ hy)⟩,fun _ => Iff.rfl⟩

end Patch

abbrev Paint (D : Subgroup G) (f : X → Y) (S L : Finset G) := Parity D → Patch f S L

namespace Paint

def clear (P : Paint D f S L) (x : X) : Prop := ∀ β, ¬ (P β).supp x

theorem clear_r (P : Paint D f S L) : Reads G f (clear P) :=
  (reads_pi (u := fun x β => (P β).supp x) (fun β => (P β).sr)).comp
    (fun t => ∀ β, ¬ t β)

def Extends (p q : Paint D f S L) : Prop := ∀ β x, (p β).supp x → (q β).supp x

theorem Extends.trans {p q r : Paint D f S L} (h : Extends p q) (h' : Extends q r) :
    Extends p r := fun β x hx => h' β x (h β x hx)

theorem Extends.clear {p q : Paint D f S L} (h : Extends p q) (x : X) (hx : clear q x) :
    clear p x := fun β hp => hx β (h β x hp)

def Bounded (p : Paint D f S L) (B : Alphabet D) (P : Subgroup D)
    (x : X) (r b : ℕ) : Prop :=
  ∀ β, (B.meter P).boundComp (B.window P r x (p β).shadow) 1 b

theorem Bounded.mono {p : Paint D f S L} {P : Subgroup D} {x : X} {r b b' : ℕ}
    (h : Bounded p B P x r b) (hb : b ≤ b') : Bounded p B P x r b' :=
  fun β => (B.meter P).boundComp_mono (fun _ h => h) le_rfl hb (h β)

/-- All estimates are tested at an anchor, using only the two lists of
periods at its own stage. -/
def Good (B : Alphabet D) (f : X → Y) (t t' : ℕ) (h V : Finset G) (x : X) :=
  spanQ (B.K f t' h x) ≤ spanQ (B.K f t V x)

def Safe (p : Paint D f S L) (B : Alphabet D) (t t' : ℕ)
    (h : Finset G) (r b : ℕ) :=
  ∀ᶠ V : Finset G in atTop, ∀ x, Good B f t t' h V x →
    Bounded p B (B.K f t V x) x r b

theorem safe_empty (D : Subgroup G) [IsMulCommutative D]
    (f : X → Y) (S L : Finset G) (B : Alphabet D) (t t' : ℕ) (h : Finset G) (r b : ℕ) :
    Safe (fun _ => Patch.empty f S L) B t t' h r b := by
  refine Eventually.of_forall fun _ _ _ β u v e => ?_
  obtain ⟨d,_,_,s,hs⟩ := e.1
  exact False.elim hs

end Paint
end SolvableHyperfinite.Grid
