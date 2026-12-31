/-
Le Chen. C2 of P:sh-contacts. From the anchor to the physical column. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.AnchorLowerTarget
public import TetrominoDeposition.Ring.VarianceDistance
public import TetrominoDeposition.Cell.FixedVarianceSquare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Lower

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The physical column differs from twice the right anchor by no more than twice the absolute
increment. Same argument as Q11 Duration.column_distance, used here independently of Q11. -/
private lemma column_error {F G : Ω → ℝ} (hF : MemLp F 2 P)
    (hd : MemLp (fun ω => G ω - F ω) 2 P) {K : ℝ}
    (hK : (∫ ω, (G ω - F ω)^2 ∂P) ≤ K) :
    let H := fun ω => 2 * max (G ω) (F ω)
    MemLp H 2 P ∧ |√(variance H P) - 2 * √(variance F P)| ≤ √(4 * K) := by
  intro H
  have hG : MemLp G 2 P := by
    simpa only [Pi.add_def, sub_add_cancel] using hd.add hF
  have hH : MemLp H 2 P := (hG.sup hF).const_mul 2
  have h₂ := hF.const_mul (2 : ℝ)
  refine ⟨hH,?_⟩
  have h := Ring.variance_distance hH h₂
  rw [variance_const_mul 2 F P, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at h
  apply h.trans
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 4))
  rw [← integral_const_mul]
  refine integral_mono (hH.sub h₂).integrable_sq (hd.integrable_sq.const_mul 4) ?_
  intro ω
  change (2 * max (G ω) (F ω) - 2 * F ω)^2 ≤ 4 * (G ω - F ω)^2
  rcases le_total (G ω) (F ω) with hf | hg
  · rw [max_eq_right hf, sub_self]
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg (G ω - F ω))
  · rw [max_eq_left hg]
    exact le_of_eq (by ring)

lemma both_variances {N : Ω → Counts} {t : Time} {b K : ℝ}
    (hF : MemLp (anchorScore N t 0 0) 2 P)
    (hd : MemLp (fun ω => anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω) 2 P)
    (hK : (∫ ω, (anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω)^2 ∂P) ≤ K)
    (hb : 0 < b) (hl : b * (t:ℝ)^(1/4:ℝ) ≤ anchorMad P N t 0)
    (herr : √(4*K) ≤ anchorMad P N t 0) :
    b^2 * √(t:ℝ) ≤ variance (anchorScore N t 0 0) P ∧
    MemLp (anchorColumn N t) 2 P ∧ b^2 * √(t:ℝ) ≤ variance (anchorColumn N t) P := by
  have hv : (anchorMad P N t 0)^2 ≤ variance (anchorScore N t 0 0) P :=
    Cell.FixedVariance.dev_sq hF
  have hm := Real.le_sqrt_of_sq_le hv
  have hq : b^2 * √(t:ℝ) ≤ (anchorMad P N t 0)^2 := by
    have hs := pow_le_pow_left₀ (by positivity) hl 2
    rw [mul_pow, ← Real.rpow_mul_natCast t.coe_nonneg,
      show (1/4:ℝ)*(↑(2:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at hs
    exact hs
  obtain ⟨hH,he⟩ := column_error (G := anchorScore N t 0 (-1)) hF hd hK
  have hh : anchorMad P N t 0 ≤ √(variance (anchorColumn N t) P) := by
    unfold anchorColumn
    linarith only [(abs_le.mp he).1, herr, hm]
  exact ⟨hq.trans hv, hH, hq.trans ((pow_le_pow_left₀
    ((Real.sqrt_nonneg _).trans herr) hh 2).trans_eq (Real.sq_sqrt (variance_nonneg _ _)))⟩

end TetrominoDeposition.Sh.Lower
