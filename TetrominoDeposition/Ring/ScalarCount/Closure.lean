/-
Le Chen. Transfer the upper variance and lower first absolute moment.
-/
module

public import TetrominoDeposition.Ring.ScalarCount.Centre
public import TetrominoDeposition.Ring.ScalarCount.Interpolation
public import TetrominoDeposition.Ring.ScalarCount.Readout

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open ScalarCount

theorem scalarCount.{u} : ScalarCount.{u} := by
  obtain ⟨C, hc, cost⟩ := wordCost.{u}
  refine ⟨C, hc, ?_⟩
  intro α L _ hl S _ P _ Z hz F hf n N hm hn hi t Y X Y₀ X₀
  have hw := wordDynamics hl
  have ha := cell_admissible hl α
  have hy : MemLp Y 2 P := moment (statistics_fixed hw ha hz n) hf
  have hx : MemLp X 2 P := moment (statistics_height hw ha hz hm hi (poisson_memLp hm hn)) hf
  have iy := hy.integrable one_le_two
  have ix := hx.integrable one_le_two
  have hy₀ : MemLp Y₀ 2 P := hy.sub (memLp_const _)
  have hx₀ : MemLp X₀ 2 P := hx.sub (memLp_const _)
  refine ⟨hy, hx, iy, ix, (hy₀.integrable one_le_two).abs, (hx₀.integrable one_le_two).abs,
    ?_, upper hy, ?_⟩
  · have h := ((countComparison.{u} n S P N hn).2.2
      (fun ω j => F (height (Z ω) j)) (hi.comp measurable_id (reader F))
      (grows hl hz hf) hy hx).2
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
  · intro d k K hd hk hK hv h4
    rw [variance_eq_integral hx.aemeasurable] at hv
    have lower := interpolate hx₀ h4.1 hd hk hK hv h4.2
    have he : (∫ ω, |Y ω - X ω| ∂P) ≤ C * Real.sqrt (t / L) := by
      simpa only [Nat.zero_add] using ((cost α L hl S P Z hz F hf).2.1 0 n N hm hn hi).2
    rw [sub_le_iff_le_add, mul_assoc (2:ℝ) C]
    exact lower.trans (shift iy ix he)

end TetrominoDeposition.Ring
