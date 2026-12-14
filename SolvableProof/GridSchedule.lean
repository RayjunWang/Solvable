import SolvableProof.GridPack

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {μ V L U L' U' : Finset G} {p : ℕ} {m : Net C.letters N f μ}

theorem shift_act (s s' : ↥S) (x : X) :
    shift (s,s') • s.val • x = s'.val • x := by
  simp [shift,mul_smul]

theorem Net.period (m : Net C.letters N f μ) {z w : X} {d : H}
    (h : C.W (6*N) d) (he : d.val • z = w) (hc : m.code z = m.code w) :
    Agree f μ (d.val • z) z := by
  have h' := m.moves z 1 d (word_one _ _) h (by simpa only [Subgroup.coe_one,one_smul,he] using hc)
  simpa using h'

def Net.Shorts (m : Net C.letters N f μ) (U : Finset G) :=
  ∀ b, C.W (3*N) b → ∀ x y, Agree f U x y →
    (m.code (b.val • x),m.mark (b.val • x),m.col (b.val • x)) =
    (m.code (b.val • y),m.mark (b.val • y),m.col (b.val • y))

theorem Net.shorts (m : Net C.letters N f μ) :
    ∀ᶠ U : Finset G in atTop, m.Shorts U := by
  have h := m.code_r.pair (m.mark_r.pair m.col_r)
  have he := (eventually_all_finset (C.F (3*N))).mpr (fun b _ => (h.move b.val).controls)
  filter_upwards [he] with U hv b hb
  exact hv b (C.mem.mpr hb)

def OnTime (m : Net C.letters N f μ) (K : Subgroup H) (q : X → Fin p)
    (t : ℕ) (V : Finset G) (i : Fin (netSize C.letters)) (j : Fin p) (z : X) :=
  m.mark z ∧ Stable C.letters t N f μ V z ∧ C.K f t V z = K ∧
    m.col z = i.val ∧ q z = j

theorem OnTime.period {q : X → Fin p} {i j} {z w : X} {d : H}
    (hz : OnTime m K q t V i j z) (h : C.W (6*N) d)
    (he : d.val • z = w) (hc : m.code z = m.code w) : d ∈ K := by
  rw [← hz.2.2.1]
  exact hz.2.1 ((mem_periods _).mpr
    ⟨C.mem.mpr (C.mono (by omega) h),m.period h he hc⟩)

def RoundColor (C : Alphabet H) (S L' U' : Finset G)
    (N : ℕ) (f : X → Y) (q : X → Fin p) :=
  ∀ z i (a b : H), C.W (3*N) a → C.W (3*N) b →
    q z = q (b.val • shift (S := S) i • a.val • z) →
      i ∈ tests f S L' U' (a.val • z)

def scheduled (E : Bridge B S C) (K : Subgroup H) (t : ℕ)
    (V : Finset G) (m : Net C.letters N f μ) (hN : 1 ≤ N)
    (hL : ∀ g ∈ L, ∃ b, C.W 1 b ∧ b.val = g)
    (hs : m.Shorts U) {q : X → Fin p} (hr : Reads G f q)
    (hq : RoundColor C S L' U' N f q) (i : Fin (netSize C.letters)) (j : Fin p) :
    View E K N f (Ready f S L U L' U') where
  Z := OnTime m K q t V i j
  code := m.code
  zr := m.mark_r.prop ((stable_reads C.letters t N f μ V).prop
    (((C.k_reads f t V).comp (· = K)).prop
      ((m.col_r.comp (· = i.val)).prop (hr.comp (· = j)) And) And) And) And
  cr := m.code_r
  er := ready_r _ _ _ _ _ _
  detects := m.detects
  cross := by
    intro x s s' hy r hR d hd a a' ha ha' z z' hz hz' he he'
    let b := a'⁻¹ * E.e s' d
    have hb : C.W (3*N) b := C.mono (by omega) (word_mul (C.inverse ha') (E.word s' hd))
    have heq : b.val • shift (s,s') • a.val • z = z' := by
      rw [he,shift_act]
      simp only [b,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,E.act,← he',inv_smul_smul]
    have htest := hq z (s,s') a b (C.mono (by omega) ha) hb
      (by rw [heq]; exact hz.2.2.2.2.trans hz'.2.2.2.2.symm)
    rw [he] at htest
    obtain ⟨g,hg,hh⟩ := test_iff.mp (hy htest)
    obtain ⟨u,hu,rfl⟩ := hL g hg
    have hr := hs b hb _ _ hh
    rw [← he,heq] at hr
    let v := E.e s' d * u
    let w := a'⁻¹*v*a
    have heq' : b.val • u.val • a.val • z = w.val • z := by
      simp only [w,v,b,Subgroup.coe_mul,mul_smul]
    rw [heq'] at hr
    obtain ⟨hc,hm,hc'⟩ := Prod.mk.inj hr |>.imp_right Prod.mk.inj
    have hw : C.W (6*N) w := C.mono (by omega)
      (word_mul (word_mul (C.inverse ha') (word_mul (E.word s' hd) hu)) ha)
    have hcc := m.sep z _ hz.1 (hm.mp hz'.1) w hw rfl
      ((hz.2.2.2.1.trans hz'.2.2.2.1.symm).trans hc')
    exact ⟨hcc.trans hc.symm,v,word_mul (E.word s' hd) hu,hz.period hw rfl hcc⟩
  same := by
    intro x s d hd a a' ha ha' z z' hz hz' he he' hc
    have hw : C.W (6*N) (a'⁻¹*E.e s d*a) := C.mono (by omega)
      (word_mul (word_mul (C.inverse ha') (E.word s hd)) ha)
    exact hz.period hw (by
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,he,E.act,← he',inv_smul_smul]) hc

end SolvableHyperfinite.Grid
