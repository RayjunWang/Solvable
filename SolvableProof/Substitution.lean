import SolvableProof.Responses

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
variable {s : Serial J} {l : J → ℕ} {Q : J → Job D I} {ss : List (Scale G)}
  {i j : J} {u v : ℕ}
variable {P : Plan H ss s Q l}

namespace Responses
variable (V : Responses P b)

def step (i : J) := includeMoves H (l i)
  (earlier s i (Q := Q) (fun j _ => V.out j))

def innerStep (i : J) (u : ℕ) := includeMoves H (l i)
  (earlier P.order (i,u) (Q := P.jobs) (fun j _ => V.Y j))

def known (i : J) (u : ℕ) : Trace G X :=
  fun x g y => g ∈ (P.B i).letters u.unpair.1 ∧
    (ss = [] → D.Move ((P.B i).den u.unpair.1) x g y) ∧ V.innerStep i u x g y

theorem stays (e : V.step i x g y) : H.row (P.B i).home x y := by
  rcases e with e|⟨j,hj,h⟩
  · exact H.mono (P.good i).base e.2
  · exact H.mono ((P.good i).past j hj) (V.use h).2.1

theorem lift_step (h : H.row (P.B i).home x y) (e : V.step i y g z) :
    V.known i ((P.B i).tag x) y g z := by
  rcases e with e|⟨j,hj,hg⟩
  · exact ⟨(P.good i).disk _ e.1.disk,fun _ => e.1.front.mono ((P.good i).first _),Or.inl e⟩
  · obtain ⟨hu,_,hl⟩ := V.use hg
    have hb : (P.B j).tag y ≤ ((P.B i).tag x).unpair.1 := by
      rw [(P.B i).expand]
      exact (P.good i).upper j hj h
    have ht := P.before.1 i ((P.B i).tag x) j ((P.B j).tag y) hj hb
    exact ⟨(P.good i).lists j hj _ _ hb hl, fun he =>
      (V.cost he (j,(P.B j).tag y) hu).mono ((P.good i).costs j hj _ _ hb),
      Or.inr ⟨_,ht,hu⟩⟩

theorem separates (i : J) : (V.out i).Separates
    (requests s i H (l i) (Q := Q) (fun j _ => V.out j)) := by
  intro a j x g y hx hy h hg he
  change Walk (V.step i) (l i) x g y at h
  have hz := h.inside (R := H.row (P.B i).home) (fun _ _ _ e => V.stays e)
  have hxy := (P.B i).tag.same hz
  have h' : Walk (V.known i ((P.B i).tag x)) (l i) x g y :=
    h.change fun _ _ _ _ _ _ k e =>
      V.lift_step (k.inside (R := H.row (P.B i).home) (fun _ _ _ a => V.stays a)) e
  have hl : g ∈ ((P.B i).letters ((P.B i).tag x).unpair.1)^(l i) :=
    h'.labels fun _ _ _ e => e.1
  have hc : ss = [] → D.Move ((P.B i).N ((P.B i).tag x).unpair.1) x g y :=
    fun e => (P.B i).cost e _ (P := V.known i ((P.B i).tag x))
      (fun _ _ _ a => ⟨a.1,a.2.1 e⟩) h'
  have hr : Walk (V.innerStep i ((P.B i).tag x)) (l i) x g y :=
    h'.map fun _ _ _ e => e.2.2
  have ha : (((V.Y (i,(P.B i).tag x)).layer a).F.atI j).dom x := hx.2
  have hb : (((V.Y (i,(P.B i).tag y)).layer a).F.atI j).dom y := hy.2
  rw [← hxy] at hb
  exact ⟨hxy,V.sep (i,(P.B i).tag x) a j ha hb ⟨hc,hr⟩ ⟨hg,hl⟩ ⟨he,hz⟩⟩

theorem success : Success s H Q l V.out :=
  fun i => ⟨V.out_control i,V.out_covers i,V.separates i⟩

end Responses

theorem simultaneous (H : Home D) (ss : List (Scale G)) :
    Simultaneous H ss := by
  induction ss with
  | nil =>
    intro I J _ s Q l h
    obtain ⟨P⟩ := plan_exists s Q l h
    obtain ⟨V⟩ := responses_nil P
    exact ⟨V.out,V.success⟩
  | cons S ss ih =>
    intro I J _ s Q l h
    obtain ⟨P⟩ := plan_exists s Q l h
    obtain ⟨V⟩ := responses_cons P ih
    rw [List.length_cons,pow_succ']
    exact ⟨V.out,V.success⟩

end Merge

end Sys
end SolvableHyperfinite
