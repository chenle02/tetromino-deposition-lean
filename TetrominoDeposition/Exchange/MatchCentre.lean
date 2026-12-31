/-
Le Chen. The offset of a witness from its own prefix, as `rebuild` takes it, and the
middle of the comparison: the witness i of l up to the cut and the witness A after it. The
slack τ is paid in the middle. Book, Chapter 16, "A comparison through a specified site": the
two costs used at zero are q_J(0) = o(1) and q_A(0) = 0.
-/
module

public import TetrominoDeposition.Exchange.MatchOffsets
public import TetrominoDeposition.Exchange.MatchSuffix

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables

/-- The offset p_i at the time x from the cost u of the prefix, the offer included, and the
least cost m of the class. -/
def lead (B κ m u : ℝ) : ℝ := (u - m + κ)/B

lemma lead_cost {B κ m u : ℝ} (hB : 0 < B) : u = m - κ + lead B κ m u * B := by
  rw [lead,div_mul_cancel₀ _ hB.ne']; ring

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {s : System} {q : Bool → History}
  {c : Bool → ℝ}

/-- After the cut the witness A costs at most the witness i, up to the slack τ and the
tolerance η: at the cut they are within 2 of each other. -/
theorem tail_zero (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (hW : 2 ≤ δ * S.W r)
    (i J : Bool) : tail v (q J) 0 ≤ tail v (q i) 0 + (τ+η) * S.B r := by
  obtain ⟨hO,hw,hC,-,⟨hr,hW0,hB,hδ,hδ1⟩,-,-⟩ := h
  obtain ⟨r1,r2,-⟩ := hO.room
  have on {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) : (q J).On none (before x) :=
    run_on (hw.runs J).1 (by linarith) (by linarith)
  have near {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) :
      |((q J).site (before x):ℝ)| ≤ K * S.W r :=
    hw.range J _ (on h1 h2 J) (abs_le.mpr ⟨h1,h2⟩)
  have sep (J : Bool) : Separated none r (S.W r) 8 K (1/16) (before 0) (before r)
      ((q J).site (before 0)) ((q i).site (before r)) :=
    ⟨before_layer _ _,before_layer _ _,abs_le.mpr ⟨show -(8*r) ≤ 0 by linarith,
      show (0:ℝ) ≤ 8*r by linarith⟩,abs_le.mpr ⟨show -(8*r) ≤ r by linarith,
      show r ≤ 8*r by linarith⟩,show 1/16*r ≤ r - 0 by linarith,
      near (by linarith) (by linarith) J,near (by linarith) (by linarith) i⟩
  have hn : |((q i).site (before 0) : ℝ) - (q J).site (before 0)| ≤ δ * S.W r := by
    have h1 := abs_sub ((q i).site (before 0) : ℝ) ((q J).site (before 0))
    have h2 := hw.cut i
    have h3 := hw.cut J
    linarith
  have h1 := suffix_le hO.good (CuttingPlanarity.cutting s.axis) (hw.runs J) (hw.runs i)
    (Interior.cyl_before hr.le) (on (by linarith) (by linarith) J)
    (on (by linarith) (by linarith) i) (on (by linarith) (by linarith) i) (hw.slack J) hC
    (mul_nonneg hδ hr.le) (mul_nonneg hδ hW0) (sep J) (sep i) hn
  simp only [tail]
  linarith

/-- The middle of the comparison: follow the witness i from -x to the cut, and the witness A
from the cut to y. The offsets are those that `rebuild` takes. -/
theorem centre_cost (hB : 0 < S.B r) (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
    (hW : 2 ≤ δ * S.W r) (κ : ℝ) (i : Bool) {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 8*r)
    (hy : 0 ≤ y) (hy' : y ≤ 8*r) :
    ((q i).restrict (before (-x)) (before 0)).cost v +
        ((q true).restrict (before 0) (before y)).cost v ≤
      (-lead (S.B r) κ (classCost s v i)
          (((q i).restrict (q i).first (before (-x))).cost v - c i) -
        aft v (S.B r) κ (q true) y + (η + 2*τ)) * S.B r := by
  have ht := tail_zero h hW i true
  obtain ⟨hO,hw,-,-,-,-,-⟩ := h
  obtain ⟨r1,r2,-⟩ := hO.room
  have hc := CuttingPlanarity.cutting s.axis
  have on {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) : (q J).On none (before x) :=
    run_on (hw.runs J).1 (by linarith) (by linarith)
  have o1 := on (x := -x) (by linarith) (by linarith) i
  have o2 := on (x := 0) (by linarith) (by linarith) i
  have o3 := on (x := 0) (by linarith) (by linarith) true
  have o4 := on (x := y) (by linarith) hy' true
  have e1 := cost_split hc (hw.runs i).1.1 o1 v
  have e2 := cut_cost hc (hw.runs i).1.1 o1 o2 (on_last (hw.runs i).1.1)
    (Interior.cyl_before (by linarith)) o2.2.2 v
  have e3 := cut_cost hc (hw.runs true).1.1 o3 o4 (on_last (hw.runs true).1.1)
    (Interior.cyl_before hy) o4.2.2 v
  have e : (q i).cost v = v*(s.rest + s.cut.1) - (q i).reward := by
    rw [History.cost,History.duration,(hw.runs i).1.2.1,(hw.runs i).1.2.2]
    change v*(s.rest - -s.cut.1) - _ = _
    ring
  have h1 := hw.slack i
  have h2 := lead_cost (κ := κ) (m := classCost s v i)
    (u := ((q i).restrict (q i).first (before (-x))).cost v - c i) hB
  have h3 := aft_cost (v := v) (κ := κ) (x := y) (q := q true) hB
  simp only [tail] at ht h3
  have h4 : classCost s v i = v*(s.rest+s.cut.1) - s.best i := rfl
  linarith

end TetrominoDeposition.Exchange.Match
