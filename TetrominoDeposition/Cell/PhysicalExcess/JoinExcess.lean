/-
Le Chen. Excess above one from an independent lower bound. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.JoinAverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell.PhysicalExcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Charge the excess of X to the difference from Z and the fluctuations
of Z, when Z has mean at most one. -/
lemma join_excess {X Z : Ω → ℝ} (hx : Integrable X P) (hz : Integrable Z P)
    (hle : ∀ᵐ ω ∂P, Z ω ≤ X ω) (hme : (∫ ω, Z ω ∂P) ≤ 1) :
    (∫ ω, max (X ω - 1) 0 ∂P) ≤
      ((∫ ω, X ω ∂P) - ∫ ω, Z ω ∂P) + FixedVariance.deviation P Z := by
  let a := ∫ ω, Z ω ∂P
  have hi : Integrable (fun ω => max (X ω - 1) 0) P :=
    (hx.sub (integrable_const (1 : ℝ))).pos_part
  have hj : Integrable (fun ω => |Z ω - a|) P := (hz.sub (integrable_const a)).abs
  have hd : Integrable (fun ω => X ω - Z ω) P := hx.sub hz
  unfold FixedVariance.deviation
  rw [← integral_sub hx hz, ← integral_add hd hj]
  refine integral_mono_ae hi (hd.add hj) ?_
  filter_upwards [hle] with ω hω
  change max (X ω - 1) 0 ≤ X ω - Z ω + |Z ω - a|
  apply max_le
  · change a ≤ 1 at hme
    linarith only [hme, le_abs_self (Z ω - a)]
  · exact add_nonneg (sub_nonneg.mpr hω) (abs_nonneg _)

/-- The independent lower bound is the average of m samples of Y. -/
lemma join_bound {m : ℕ} {X Y : Ω → ℝ} {C : ℝ} (hn : 1 ≤ m) (hC : 0 < C)
    (hx : Integrable X P) (hi : MemLp Y 2 P)
    (h2 : (∫ ω, (Y ω)^2 ∂P) ≤ C^2) (hme : (∫ ω, Y ω ∂P) ≤ 1)
    {A : Fin m → Ω → ℝ} (hl : ∀ i, IdentDistrib (A i) Y P P) (hd : iIndepFun A P)
    (hle : ∀ᵐ ω ∂P, (m : ℝ)⁻¹ * (∑ i, A i) ω ≤ X ω) :
    let Δ := (∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P
    0 ≤ Δ ∧ (∫ ω, max (X ω - 1) 0 ∂P) ≤ Δ + C / Real.sqrt (m : ℝ) := by
  obtain ⟨hz, he, hb⟩ := join_average hn hC hi h2 hl hd
  have hu := join_excess hx hz hle (he.trans_le hme)
  rw [he] at hu
  exact ⟨sub_nonneg.mpr (he.symm.trans_le (integral_mono_ae hz hx hle)),
    hu.trans (add_le_add le_rfl hb)⟩

end TetrominoDeposition.Cell.PhysicalExcess
