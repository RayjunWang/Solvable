import SolvableProof.Grid
import SolvableProof.Jobs
import SolvableProof.Names

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

def band (A : Subgroup G) (L : ProperIntegerLength G) (r : ℕ) : Subgroup G where
  carrier := {g | ∃ n, IsWord (generators A L r) n g}
  one_mem' := ⟨0,word_one _ _⟩
  inv_mem' := fun ⟨n,h⟩ => ⟨n,word_inv (fun _ h => generators_inv A L r h) h⟩
  mul_mem' := fun ⟨n,h⟩ ⟨m,k⟩ => ⟨n+m,word_mul h k⟩

theorem band_le : band A L r ≤ A := by
  rintro g ⟨n,h⟩
  exact word_mem_subgroup A (fun x hx => ((mem_generators _ _ _ x).mp hx).1) h

theorem band_mono (h : n ≤ m) : band A L n ≤ band A L m := by
  rintro g ⟨k,hg⟩
  exact ⟨k,word_mono (generators_mono A L h) le_rfl hg⟩

theorem band_mem {g : G} (hg : g ∈ A) (h : L.len g ≤ r) : g ∈ band A L r :=
  ⟨1,[g],le_rfl,by simpa using (mem_generators A L r g).mpr ⟨hg,h⟩,by simp⟩

theorem band_fg (A : Subgroup G) (L : ProperIntegerLength G) (r : ℕ) : (band A L r).FG := by
  refine ⟨generators A L r,le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_⟩
  · intro g hg
    obtain ⟨h,k⟩ := (mem_generators A L r g).mp hg
    exact band_mem h k
  · rintro g ⟨n,h⟩
    exact word_mem_subgroup _ (fun _ he => Subgroup.subset_closure he) h

theorem band_conj [A.Normal] {g s : G} (hg : g ∈ band A L n)
    (h : n + 2 * L.len s ≤ m) : s*g*s⁻¹ ∈ band A L m := by
  obtain ⟨k,hg⟩ := hg
  exact ⟨k,word_conj L s h hg⟩

def Span (A : Subgroup G) (L : ProperIntegerLength G) (n : ℕ) (g : G) :=
  ∃ a ∈ band A L n, ∃ f : G, L.len f ≤ n ∧ a*f = g

variable {g h : G}

theorem Span.short (h : L.len g ≤ n) : Span A L n g :=
  ⟨1,(band _ _ _).one_mem,g,h,one_mul _⟩

theorem Span.horiz (h : g ∈ band A L n) : Span A L n g :=
  ⟨g,h,1,by rw [L.len_one]; exact Nat.zero_le _,mul_one _⟩

theorem Span.mono (hg : Span A L n g) (h : n ≤ m) : Span A L m g := by
  obtain ⟨a,ha,f,hf,rfl⟩ := hg
  exact ⟨a,band_mono h ha,f,hf.trans h,rfl⟩

theorem Span.mul [A.Normal] (hg : Span A L n g) (hh : Span A L m h) :
    Span A L (m+2*n) (g*h) := by
  obtain ⟨a,ha,f,hf,rfl⟩ := hg
  obtain ⟨b,hb,e,he,rfl⟩ := hh
  refine ⟨a*(f*b*f⁻¹),(band _ _ _).mul_mem (band_mono (by omega) ha)
    (band_conj hb (by omega)), f*e, (L.len_mul _ _).trans (by omega),?_⟩
  simp [mul_assoc]

def scale (φ : Γ →* G) (A : Subgroup G) [A.Normal] (L : ProperIntegerLength G) :
    Scale Γ where
  ok S := ∃ n, ∀ g ∈ S, Span A L n (φ g)
  finite S h := ⟨h.toFinset.sup (L.len ∘ φ),fun _ hg =>
    Span.short (Finset.le_sup (f := L.len ∘ φ) (h.mem_toFinset.mpr hg))⟩
  sub _ _ h := fun ⟨n,k⟩ => ⟨n,fun _ hg => k _ (h hg)⟩
  union _ _ h k := by
    obtain ⟨n,h⟩ := h
    obtain ⟨m,k⟩ := k
    exact ⟨n+m,fun g hg => hg.elim (fun e => (h g e).mono (by omega))
      (fun e => (k g e).mono (by omega))⟩
  mul _ _ h k := by
    obtain ⟨n,h⟩ := h
    obtain ⟨m,k⟩ := k
    refine ⟨m+2*n,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [map_mul]
    exact (h x hx).mul (k y hy)

theorem Span.finite_image {S : Set Γ} (hc : (scale φ ρ.ker L).ok S) :
    ((ρ.comp φ) '' S).Finite := by
  obtain ⟨n,h⟩ := hc
  apply ((L.finite_ball n).image ρ).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,ha,f,hf,he⟩ := h g hg
  have hh : ρ a = 1 := band_le ha
  exact ⟨f,hf,by simp [MonoidHom.comp_apply,← he,hh]⟩

end SolvableHyperfinite.Charts
