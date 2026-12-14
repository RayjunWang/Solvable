import SolvableProof.Planning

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

def Plan.jobs (P : Plan H ss s Q l) (a : J × ℕ) : Job D I := (P.B a.1).task a.2

structure Responses (P : Plan H ss s Q l) (b : ℕ) where
  Y : ∀ a, Answer (P.jobs a) b
  control : ∀ a, (Y a).Control H
  covers : ∀ a, (Y a).Covers
  sep : ∀ a, (Y a).Separates (fun x g y =>
    (ss = [] → D.Move ((P.B a.1).N a.2.unpair.1) x g y) ∧
    requests P.order a H (l a.1) (Q := P.jobs) (fun j _ => Y j) x g y)
  cost : ss = [] → ∀ a, (Y a).Budget ((P.B a.1).cap a.2)

theorem responses_nil (P : Plan H [] s Q l) : Nonempty (Responses P 1) := by
  have h (a : J × ℕ) : ∃ Y : Answer (P.jobs a) 1,
      Y.Budget ((P.B a.1).cap a.2) ∧ Y.Covers ∧
      Y.Separates (D.Move ((P.B a.1).N a.2.unpair.1)) :=
    (P.B a.1).next a.2
  choose Y hY using h
  refine ⟨Y,?_,fun a => (hY a).2.1,?_,fun _ a => (hY a).1⟩
  · intro a
    exact Answer.controlled (H := H) (Q := Q a.1) (m := (P.B a.1).home)
      (C := ((P.B a.1).letters a.2.unpair.1)^(l a.1))
      (L := (P.B a.1).limit a.2) (t := (P.B a.1).inner a.2.unpair.1)
      (u := a.2.unpair.2) ((P.B a.1).ok_limit _) (hY a).1
  · intro a i j x g y hx hy h hg he
    exact (hY a).2.2 _ _ hx hy (h.1 rfl) hg he

theorem responses_cons [Finite I] {S : Scale G} (P : Plan H (S :: ss) s Q l)
    (ih : Simultaneous H ss) : Nonempty (Responses P (2*2^ss.length)) := by
  obtain ⟨Y,hY⟩ := eliminate ih P.order P.jobs (fun a => l a.1)
    (fun a => (P.B a.1).cap a.2) (fun a => (P.B a.1).next _)
  exact ⟨Y, fun a => (hY a).1,fun a => (hY a).2.1,
    fun a i j _ _ _ hx hy h hg he => (hY a).2.2 _ _ hx hy h.2 hg he, by simp⟩

namespace Responses

variable (V : Responses P b)

def piece (i : J) (r : I) : Layer D (b*(Q i).count r) :=
  Layer.paste (P.B i).tag.adm.bm (fun u => (V.Y (i,u)).layer r)

theorem piece_dom (i : J) (r : I) : (V.piece i r).F.dom x ↔
    ((V.Y (i,(P.B i).tag x)).layer r).F.dom x :=
  Layer.paste_dom (D := D) (n := b*(Q i).count r) (P.B i).tag.adm.bm (fun u => (V.Y (i,u)).layer r)

def out (i : J) : Answer (Q i) b where
  layer := V.piece i
  here r x h := ((V.Y (i,(P.B i).tag x)).here r ((V.piece_dom i r).mp h)).1
  area r x _ _ h := ((V.Y (i,(P.B i).tag x)).area r h.2).1
  keep r x _ _ h := ((V.Y (i,(P.B i).tag x)).keep r h.2).1

theorem out_control (i : J) : (V.out i).Control H := by
  intro r
  apply Layer.paste_control (H := H) (n := b*(Q i).count r) (P.B i).tag.adm.bm (fun u => (V.Y (i,u)).layer r)
  · intro p x
    obtain ⟨n,hn⟩ := (P.B i).tag.adm.bounded p x
    exact ⟨n,fun y h => hn y h.2⟩
  · exact fun u => V.control (i,u) r

theorem out_covers (i : J) : (V.out i).Covers := by
  apply (Small.count (fun u => V.covers (i,u))).sub
  rintro x ⟨hx,hn⟩
  refine ⟨(P.B i).tag x,((P.B i).task_dom x).mpr hx,?_⟩
  exact fun ⟨r,h⟩ => hn ⟨r,(V.piece_dom i r).mpr h⟩

theorem use (e : (V.out i).Uses x g y) :
    (V.Y (i,(P.B i).tag x)).Uses x g y ∧ H.row (P.B i).home x y ∧
      g ∈ (P.B i).limit ((P.B i).tag x) := by
  obtain ⟨r,hr⟩ := e
  exact ⟨⟨r,hr.2⟩,((V.Y (i,(P.B i).tag x)).area r hr.2).2,
    ((V.Y (i,(P.B i).tag x)).keep r hr.2).2⟩

end Responses

end Merge

end Sys
end SolvableHyperfinite
