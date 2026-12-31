/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchAssembled.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Joins
public import TetrominoDeposition.Sh.UprightMatch.Join

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Shells.Lines

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {sk sl : System}
  {qk ql : Bool → History} {ck cl : Bool → ℝ}

/-- E:tt-offsets. The lines of the four strips: the outer ends of 1 and 4 are at the witnesses
of k, the inner ends of 2 and 3 at those of l, and the lines meet at z i and z'. -/
def line₁ (S : Scales) (v r κ : ℝ) (sk : System) (qk : Bool → History) (ck : Bool → ℝ)
    (z : Bool → ℝ) (i : Bool) : Datum :=
  ((qk i).site (before (-(2*r)))/S.W r,z i,-leadAt S v r κ sk qk ck i (-(2*r)))
def line₂ (S : Scales) (v r κ' : ℝ) (sl : System) (ql : Bool → History) (cl : Bool → ℝ)
    (z : Bool → ℝ) (i : Bool) : Datum :=
  (z i,(ql i).site (before (-(r/2)))/S.W r,leadAt S v r κ' sl ql cl i (-(r/2)))
def line₃ (S : Scales) (v r κ' : ℝ) (ql : Bool → History) (z' : ℝ) : Datum :=
  ((ql true).site (before (r/2))/S.W r,z',aft v (S.B r) κ' (ql true) (r/2))
def line₄ (S : Scales) (v r κ : ℝ) (qk : Bool → History) (z' : ℝ) : Datum :=
  (z',(qk true).site (before (2*r))/S.W r,-aft v (S.B r) κ (qk true) (2*r))

theorem rebuild_lines {X Y : AxisZ} {o : ZeroOption} {p : History} {t₀ t₁ : Fin 4 → ℝ}
    (hk : Outside S v r D₀ ξ ξ' w τ R K L δ η sk qk ck)
    (hl : Outside S v r D₀ ξ ξ' w τ R K L δ η sl ql cl)
    (hB : 0 < S.B r) (hW : 0 < S.W r) (hY : Cutting Y) (hX : Cutting X)
    (hp : p.Across Y o (before (-sk.cut.1)) (before sk.rest)) {J i : Bool} {g : ℝ}
    (ho : Offered sk J p.start g) (h01 : ∀ j, t₀ j ≤ t₁ j) (hlt : ∀ j k, j < k → t₁ j < t₀ k)
    (h0 : ∀ j, p.On o (before (t₀ j))) (h1 : ∀ j, p.On o (after (t₁ j)))
    {κ κ' D e ε d h R' : ℝ} {σ : Fin 4 → ℝ} {z : Bool → ℝ} {z' : ℝ}
    {K₀ A₀ L₀ δ₀ η₀ A₁ L₁ : ℝ}
    (f₁ : Follow S v (-(2*r)) 1 e (σ 0) D r (line₁ S v r κ sk qk ck z i) p (t₀ 0) (t₁ 0))
    (f₂ : Follow S v (-r) (1/2) e (σ 1) D r (line₂ S v r κ' sl ql cl z i) p (t₀ 1) (t₁ 1))
    (f₃ : Follow S v (r/2) (1/2) e (σ 2) D r (line₃ S v r κ' ql z') p (t₀ 2) (t₁ 2))
    (f₄ : Follow S v r 1 e (σ 3) D r (line₄ S v r κ qk z') p (t₀ 3) (t₁ 3))
    (d₁ : |(line₁ S v r κ sk qk ck z i).1| ≤ D ∧ |z i| ≤ D)
    (d₂ : |(line₂ S v r κ' sl ql cl z i).2.1| ≤ D)
    (d₃ : |(line₃ S v r κ' ql z').1| ≤ D ∧ |z'| ≤ D)
    (d₄ : |(line₄ S v r κ qk z').2.1| ≤ D)
    (a₀ : -(2*r) ≤ t₀ 0) (a₁ : t₁ 1 < -(r/2)) (a₂ : r/2 < t₀ 2) (a₃ : t₁ 3 ≤ 2*r)
    (hV : (cost v p) - g ≤ classCost sk v J - (∑ j, σ j - 1)*S.B r)
    (pre : SeesSame Y sk.axis p p.first (before (t₀ 0)))
    (suf : SeesSame Y sk.axis p (after (t₁ 3)) p.last)
    (mid : ∀ i j : Fin 4, i.val+1 = j.val → SeesSame Y X p (after (t₁ i)) (before (t₀ j)))
    (hT₀ : Swaps.BoundedPaths X o v r (S.W r) (S.B r) 8 K₀ A₀ L₀ δ₀ η₀)
    (hT₁ : Swaps.BoundedPaths X o v r (S.W r) (S.B r) 8 K A₁ L₁ δ η)
    (hr : Swaps.Returns sl.axis none v r (S.W r) (S.B r) K h η)
    (hR : L₀*S.W r < R') (hreg : ∀ y (j : ℤ) b, h*r ≤ |y| → |y| ≤ r/2 → |(j:ℝ)| < R' →
      (Launch X y (j,b) ↔ Launch sl.axis y (j,b)))
    (hA₀ : 1 - leadAt S v r κ' sl ql cl i (-(r/2)) - aft v (S.B r) κ' (ql true) (r/2) +
      4*e + 4*ε ≤ A₀)
    (he : 0 ≤ e) (hed : e ≤ d) (heδ : 2*e ≤ δ₀) (hDδ : (1+D)*e ≤ δ) (hDK : D+(1+D)*e ≤ K)
    (hDK₀ : D+(1+D)*e ≤ K₀) (hD : 0 ≤ D) (hd : 2*h ≤ d) (hd₀ : d ≤ δ₀) (hd₁ : d ≤ δ)
    (hd' : d ≤ 1) (hh : 0 < h) (hh' : h ≤ 1/16) (hη₀ : η₀ ≤ ε) (hη₁ : 7*η ≤ ε)
    (hτ : η+τ ≤ ε) (hL : L₀ ≤ K) (hf : (1+D)*e + η₀ ≤ δ) :
    ∃ (u : History) (y : ℝ), 0 ≤ y ∧ (Windows.best sl i) - (cl i + (pay u)) = y*S.B r ∧
      sl.Runs none i u (cl i) ∧
      (y + (if i = J then 0 else ξ) - (4*e+5*ε))*S.B r ≤
        (cost v p) - g - (classCost sk v J - (∑ j, σ j)*S.B r) ∧
      (∀ a ∈ Icc (before (-(7/16*r))) (before (-(h*r))), u.site a = p.site a) ∧
      (∀ a ∈ Icc (before (r/8)) (before (7/16*r)), u.site a = p.site a) ∧
      |(p.site (before (-(h*r))):ℝ) - u.site (before 0)| ≤ η*S.W r ∧
      |(p.site (after (h*r)):ℝ) - u.site (before 0)| ≤ (η₀+η)*S.W r ∧
      (∀ a, IsLayer o a → after (t₁ 1) ≤ a → a ≤ before (t₀ 2) →
        |(p.site a:ℝ)| ≤ L₀*S.W r) ∧
      (∀ a ∈ Icc (ql i).first (before (-(r/2))), u.site a = (ql i).site a) ∧
      (∀ a ∈ Icc (before (r/2)) (ql true).last, u.site a = (ql true).site a) ∧
      ∃ t, Endpoints sl.axis none (before (-(r/2))) (before (r/2))
        ((ql i).site (before (-(r/2)))) ((ql true).site (before (r/2))) t ∧
        (cost v t) ≤ (A₀+7*η)*S.B r ∧
        ∀ a ∈ Icc (before (-(r/2))) (before (r/2)), u.site a = t.site a := by
  have hr0 := hk.pos.1
  have her : e*r ≤ d*r := mul_le_mul_of_nonneg_right hed hr0.le
  obtain ⟨r1,r2,-⟩ := hl.orig.room
  have on {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) : (ql J).On none (before x) :=
    run_on (hl.wit.runs J).1 (by linarith) (by linarith)
  have hξ : 0 ≤ if i = J then 0 else ξ := by
    split_ifs
    · exact le_rfl
    · have := mul_nonneg_iff_of_pos_right hB (b := τ)
      have h1 := hl.wit.slack i
      have h2 := runs_best hl.orig.good (hl.wit.runs i)
      have h3 : 0 ≤ τ := this.mp (by linarith)
      exact h3.trans hl.small.1
  have weak {m x y t : ℝ} (h : m + (x-(η+τ))*S.B r ≤ y) (ht : t ≤ x) :
      m + (t-ε)*S.B r ≤ y :=
    le_trans (by linarith [mul_le_mul_of_nonneg_right (show t-ε ≤ x-(η+τ) by linarith) hB.le]) h
  have hu := weak (first_follow hB hk hW κ (i := i) hY hp ho f₁ rfl d₁.1 a₀ he hDδ hDK (h0 0) pre)
    le_rfl
  have hw := weak (last_follow hB hk hW κ (i := true) hY hp f₄ (by ring) rfl d₄ a₃ he hDδ hDK
    (h1 3) suf) le_rfl
  have n (j : Fin 4) : -(2*r) ≤ t₀ j ∧ t₁ j ≤ 2*r := by
    constructor
    · rcases (Fin.zero_le j).eq_or_lt with q | q
      · subst q; exact a₀
      · linarith [hlt 0 j q,h01 0]
    · rcases (Fin.le_last j).eq_or_lt with q | q
      · subst q; exact a₃
      · have := hlt j 3 q
        linarith [h01 3]
  have n₀ (j : Fin 4) : |t₀ j| ≤ 8*r :=
    abs_le.mpr ⟨by linarith [(n j).1],by linarith [(n j).2,h01 j]⟩
  have n₁ (j : Fin 4) : |t₁ j| ≤ 8*r :=
    abs_le.mpr ⟨by linarith [(n j).1,h01 j],by linarith [(n j).2]⟩
  have k₀ : (D+(1+D)*e)*S.W r ≤ K₀*S.W r := mul_le_mul_of_nonneg_right hDK₀ hW.le
  have kδ : 2*e*r ≤ δ₀*r := mul_le_mul_of_nonneg_right heδ hr0.le
  have kη : η₀*S.B r ≤ ε*S.B r := mul_le_mul_of_nonneg_right hη₀ hB.le
  have j₁ := (short_join hY hp.1 (h1 0) (h0 1) (hlt 0 1 (by decide)) (mid 0 1 rfl) hT₀ (n₁ 0)
    (n₀ 1) ((f₁.stop_near hW d₁.2).trans k₀) ((f₁.gap f₂ (by ring)).trans kδ)).1
  have j₂ := (short_join hY hp.1 (h1 2) (h0 3) (hlt 2 3 (by decide)) (mid 2 3 rfl) hT₀ (n₁ 2)
    (n₀ 3) ((f₃.stop_near hW d₃.2).trans k₀) ((f₃.gap f₄ (by ring)).trans kδ)).1
  have g₁ := f₂.last
  have g₂ := f₃.first
  obtain ⟨m₁,-⟩ := face_witness hW f₂.stop rfl d₂
  obtain ⟨m₂,-⟩ := face_witness hW f₃.start rfl d₃.1
  exact rebuild hY hX hp.1 h01 hlt h0 h1 hl.orig.good (CuttingPlanarity.cutting sl.axis)
    (x := if i = J then 0 else ξ) (pk := leadAt S v r κ sk qk ck i (-(2*r)))
    (qk := aft v (S.B r) κ (qk true) (2*r)) hξ hB hW.le hr0 (hl.wit.runs i) (hl.wit.runs true)
    (on (by linarith) (by linarith) i) (on (by linarith) (by linarith) true)
    (lead_cost hB) (aft_cost hB) hV hu hw f₁.cost f₂.cost f₃.cost f₄.cost
    (by linarith) (by linarith) hA₀ hT₀ hT₁ hl.conn hr (mid 1 2 rfl) hR hreg a₁ a₂
    (by linarith) (by linarith) hd hd₀ hd₁ hd' hh hh' hl.pos.2.2.2.1 hη₁ hL
    ((f₂.stop_near hW d₂).trans k₀)
    (hl.wit.range i _ (on (by linarith) (by linarith) i)
      (abs_le.mpr ⟨show -(8*r) ≤ -(r/2) by linarith,show -(r/2) ≤ 8*r by linarith⟩))
    (hl.wit.range true _ (on (by linarith) (by linarith) true)
      (abs_le.mpr ⟨show -(8*r) ≤ r/2 by linarith,show r/2 ≤ 8*r by linarith⟩))
    m₁ m₂ (by positivity) hf

end TetrominoDeposition.Sh.Upright.MatchPort
