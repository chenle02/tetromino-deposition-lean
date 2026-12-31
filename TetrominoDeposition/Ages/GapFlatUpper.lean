/-
Le Chen. The displacement penalty controls the upper tail at the flat winner. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapPenaltyDef
public import TetrominoDeposition.Ages.GapFlatMoment
public import TetrominoDeposition.Ages.GapPinWinner

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace GapRow
universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap δ : ℝ}

lemma flat_upper (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) {β : ℝ}
    (hb : 0 < β) (hp : Y.Penalty β) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, X.law.real {ω | (1/8)*Y.B n < Y.flat n ω} ≤ δ := by
  let z := max 1 (G.D/(δ/2)/G.d)
  have hz : 1 ≤ z := le_max_left _ _
  have he : G.D*Real.exp (-G.d*z) ≤ δ/2 := by
    have hu : G.D/(δ/2) ≤ G.d*z := (div_le_iff₀' G.hd).mp (le_max_right _ _)
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀' (half_pos hδ)).mp
      (hu.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  let A := max 1 (G.D*z)
  have hA : 1 ≤ A := le_max_left _ _
  filter_upwards [hp A hA (1/8) (by norm_num) _ (half_pos hδ)] with n hn
  obtain ⟨Z,_,hw,_,ht⟩ := G.pin_winner (Y.one n)
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add ((ht z hz).trans he) (hn 0 le_rfl)).trans_eq (add_halves δ)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hw] with ω hω hflat
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hW : 0 < Y.W n := G.W_pos (Y.one n)
  have hx : |(Z ω:ℝ)| ≤ A*Y.W n :=
    (le_of_not_gt h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW.le)
  refine ⟨Z ω,0,hx,?_,_,hω,?_⟩
  · rw [Int.cast_zero,abs_zero]
    exact (abs_nonneg _).trans hx
  · have hH : 0 < Y.H n := G.H_pos (Y.one n)
    exact (sub_le_self _ (mul_nonneg (mul_pos hb hH).le (abs_nonneg _))).trans_lt
      ((add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hflat))

end GapRow

end TetrominoDeposition.Ages.Diagram
