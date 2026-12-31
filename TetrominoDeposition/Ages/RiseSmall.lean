/-
Le Chen. A uniform small-probability test for the second norm of the rise. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RiseSmallTail
public import TetrominoDeposition.Ages.RiseSmallSquare
public import TetrominoDeposition.Ages.TailMomentPower

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

/-- The probability threshold depends only on the two path tail constants. -/
lemma rise_small {k K : ℝ} (hk : 0 < k) (hK : 0 < K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r l ξ D : ℝ}, X.KernelInput → X.Tails k K u r l D ξ →
      0 ≤ r → 0 < l → 0 < D →
      Integrable (fun ω => (X.rise u r (D/l) ω)^2) X.law →
      X.law.real {ω | ε*D < X.rise u r (D/l) ω} ≤ ε →
      Real.sqrt (∫ ω, (X.rise u r (D/l) ω)^2 ∂X.law) ≤ D/8 := by
  have hF : 0 ≤ tailFactor k (2*K) 4 := by
    unfold tailFactor
    exact mul_nonneg ((mul_nonneg zero_le_two hK.le).trans (le_max_left _ _))
      (tsum_nonneg fun _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
  obtain ⟨ε,hε,H,hH,hbound⟩ := rise_small_params hF
  refine ⟨ε,hε,?_⟩
  intro Ω _ X u r l ξ D hker ht hr hl hD hi hp
  have hn := X.rise_nonneg u r (div_pos hD hl).le
  have hf : AEMeasurable (X.rise u r (D/l)) X.law := by
    simpa only [Real.sqrt_sq (hn _)] using hi.aemeasurable.sqrt
  obtain ⟨hj,h₄⟩ := tail_power hf (Eventually.of_forall hn) hk hD
    (rise_small_tail hker ht hr hl hD) 4
  exact rise_small_square hf hn hi hj h₄ hD hH hbound hp

end TetrominoDeposition.Ages.Diagram
