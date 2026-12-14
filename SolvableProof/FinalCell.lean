import SolvableProof.Realize

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable {P R : I → Finset Γ} {c : I → ℕ}
  {q N : ℕ} {M : Set (Subgroup Γ)} {x y : X} {g w v : Γ}

namespace Scene

variable (Z : Scene c P R M) (W : Transfer D 0 N Z.F) (b : Bool)

def sample (x : X) : Z.U → Fin Z.q := fun u => Z.name W b x u.val

def restore (f : Z.U → Fin Z.q) : Name Γ Z.q :=
  ⟨fun g => if h : g ∈ Z.U then f ⟨g,h⟩ else ⟨0,lt_of_lt_of_le (Nat.succ_pos _) Z.enough⟩⟩

variable (i : I) (j : Fin (c i))

theorem bm_sample : Measurable (Z.sample W b) :=
  measurable_pi_lambda _ (fun _ => Z.name_bm W b _)

theorem restores (x : X) :
    (Z.a.a i j).useAt (Z.restore (Z.sample W b x)) = Z.selects W b i j x ∧
    (Z.a.a i j).rep (Z.restore (Z.sample W b x)) = Z.representative W b i j x :=
  Z.query i j _ _ (fun g hg => by simp [restore,hg,sample])

theorem bm_selects : BM (Z.selects W b i j) :=
  (BM.test (Z.bm_sample W b) (fun z => (Z.a.a i j).useAt (Z.restore z))).of_iff
    (fun x => iff_of_eq (Z.restores W b i j x).1)

theorem bm_reading : Measurable (Z.reading W b i j) := by
  have h := pick_meas (g := fun x f => W.read b ((Z.a.a i j).rep (Z.restore f) • x))
    (Z.bm_sample W b) (fun f => (W.bm_read b).comp (measurable_const_smul _))
  have e : (fun x => W.read b ((Z.a.a i j).rep (Z.restore (Z.sample W b x)) • x)) =
      Z.reading W b i j := funext fun x => by rw [(Z.restores W b i j x).2]; rfl
  exact e ▸ h

def domain (Q : Job D I) (x : X) := Q.dom x ∧ W.good b x ∧ Z.selects W b i j x

theorem bm_domain (Q : Job D I) : BM (Z.domain W b i j Q) :=
  Q.bm.conj ((W.bm_good b).conj (Z.bm_selects W b i j))

def cell (Q : Job D I) : Cell D.toAmbient where
  rel x y := Z.domain W b i j Q x ∧ Z.domain W b i j Q y ∧ Q.area i x y ∧
      Z.reading W b i j x = Z.reading W b i j y
  br := ((Z.bm_domain W b i j Q).pull measurable_fst).conj
    (((Z.bm_domain W b i j Q).pull measurable_snd).conj ((Q.area i).br.conj
      (BM.eq ((Z.bm_reading W b i j).comp measurable_fst)
        ((Z.bm_reading W b i j).comp measurable_snd))))
  ambient _ _ e := (Q.area i).ambient e.2.2.1
  rev _ _ e := ⟨e.2.1,e.1,(Q.area i).rev e.2.2.1,e.2.2.2.symm⟩
  join _ _ _ e h := ⟨e.1,h.2.1,(Q.area i).join e.2.2.1 h.2.2.1,e.2.2.2.trans h.2.2.2⟩

theorem dom (Q : Job D I) : (Z.cell W b i j Q).dom x ↔ Z.domain W b i j Q x :=
  ⟨fun h => h.1,fun h => ⟨h,h,(Q.area i).refl _,rfl⟩⟩

def shift (x y : X) := (Z.representative W b i j y)⁻¹ * Z.representative W b i j x

def bound := 2*W.cost+Z.U.sup D.L.len

theorem move (h : Z.cell W b i j Q x y) : D.Move (Z.bound W) x (Z.shift W b i j x y) y := by
  let v := Z.representative W b i j x
  let w := Z.representative W b i j y
  have hv : w ∈ R i := Z.a.mem _ _ _ h.2.1.2.2
  have ht : D.P W.cost (w • y) (v • x) := W.bound b h.2.2.2.symm
  have hh := ht.shift w⁻¹
  rw [inv_smul_smul,←mul_smul,D.L.len_inv] at hh
  exact ⟨(Q.area i).ambient h.2.2.1,
    hh.larger (Nat.add_le_add_left (Finset.le_sup (f := D.L.len) (Z.mem i hv)) _)⟩

theorem shift_mem (h : Z.cell W b i j Q x y) :
    Z.shift W b i j x y ∈ (R i)⁻¹ * R i := by
  exact Finset.mul_mem_mul (Finset.inv_mem_inv (Z.a.mem _ _ _ h.2.1.2.2)) (Z.a.mem _ _ _ h.1.2.2)

end Scene

end SolvableHyperfinite.Charts
