import SolvableProof.Slots

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

/-- An auxiliary family is indexed by a positive choice. The complementary
domain has index none. Its test list is contained in the horizontal subgroup. -/
structure Panel (A : Subgroup Γ) (k : ℕ) (F S : Finset Γ) where
  q : ℕ
  R : Finset Γ
  T : Finset Γ
  code : (T → Clock.Color) ↪ Fin q
  one : 1 ∈ T
  ratios : ∀ v ∈ R, ∀ w ∈ R, ∀ g ∈ S, w*g*v⁻¹ ∈ T
  piece : Option (Fin k) → Piece Γ q
  mem : ∀ i z, (piece i).useAt z → (piece i).rep z ∈ R
  clear : ∀ z, (∀ i, ¬ (piece (some i)).useAt z) → (piece none).useAt z
  horiz : ∀ z, (piece none).useAt z → (piece none).rep z ∈ A
  ok : ∀ i z g, (piece i).On (i.elim F (fun _ => S)) z g
  U : Finset Γ
  sub : R ⊆ U
  localize : ∀ i (z y : Name Γ q), (∀ v ∈ U, z v = y v) →
    (piece i).useAt z = (piece i).useAt y ∧ (piece i).rep z = (piece i).rep y

theorem panel [IsMulCommutative π.ker] (C : Config D π) (p : ℕ) (F S : Finset Γ)
    (hF : ∀ g ∈ F, g ∈ C.Λ p) :
    Nonempty (Panel (C.Λ p) (Grid.size (C.Λ p)) F S) := by
  obtain ⟨R,Y,hR,_,hr⟩ := Grid.grid (A := π.ker) (D := C.Λ p) band_le (band_fg _ _ _) F S hF
  let V := R ∪ Y
  let T := insert 1 (V*S*V⁻¹)
  letI : Fintype (T → Clock.Color) := Fintype.ofFinite _
  let q := Fintype.card (T → Clock.Color)
  let k := Grid.size (C.Λ p)
  obtain ⟨a⟩ := hr (Name Γ q) (Fin q) Name.see
  let clear (z : Name Γ q) := ∀ i, ¬ (a.extra i).supp z
  have hc : Reads Γ Name.see clear :=
    (reads_pi (u := fun z i => (a.extra i).supp z) (fun i => (a.extra i).sr)).comp
      (fun f => ∀ i, ¬f i)
  let b : Option (Fin k) → Piece Γ q
    | none => ⟨clear,a.rep,hc,a.rr⟩
    | some i => ⟨(a.extra i).supp,(a.extra i).rep,(a.extra i).sr,(a.extra i).rr⟩
  let f (z : Name Γ q) (i : Option (Fin k)) := ((b i).useAt z,(b i).rep z)
  obtain ⟨U,hU⟩ := reads_pi (u := f) (fun i => (b i).sr.pair (b i).rr)
  refine ⟨q,V,T,(Fintype.equivFin _).toEmbedding,Finset.mem_insert_self _ _,?_,b,?_,
    fun _ h => h,fun z _ => hR _ (a.mem z),?_,V ∪ U,Finset.subset_union_left,?_⟩
  · exact fun _ hv _ hw _ hg => Finset.mem_insert_of_mem (Finset.mul_mem_mul
      (Finset.mul_mem_mul hw hg) (Finset.inv_mem_inv hv))
  · rintro (_|i) z hz
    · exact Finset.mem_union_left _ (a.mem z)
    · exact Finset.mem_union_right _ ((a.extra i).inList z hz)
  · rintro (_|i) z g hx hy hg
    · simpa only [b,←mul_smul,Name.shift] using a.agree z g hg hx hy
    · simpa only [b,←mul_smul,Name.shift] using (a.extra i).same z g hg hx hy
  · intro i z y h
    have e := hU z y (fun g hg => by simpa only [Name.shift] using h _ (Finset.mem_union_right _ hg))
    exact Prod.mk.inj (congrFun e i)

end Parallel
end SolvableHyperfinite
