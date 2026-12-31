/-
Le Chen. Ranges and costs on subintervals of ordinary paths. Book, Chapter 16
(L:tt-ordinary).
-/
module

public import TetrominoDeposition.Shells.Intervals.Control
public import TetrominoDeposition.Shells.Intervals.Interfaces
public import TetrominoDeposition.Shells.LineInput.Closure
public import TetrominoDeposition.Shells.Variables.Exponents
public import TetrominoDeposition.Cell.EvenVelocity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells

open Variables Intervals

theorem ordinarySupply.{u} : OrdinarySupply.{u} := by
  intro α hα Ω _ P _ N B clocks h f v S phys costs
  have main : Shells.Intervals (P.prod P) f S (v 0) := by
    intro K hK
    obtain ⟨B₀, hB, costs⟩ := costs
    obtain ⟨J, hJ, hr⟩ := large_J phys B₀
    obtain ⟨ε, hε, hε', small⟩ := small_eps hJ
    obtain ⟨F, C, k, hF, hC, hk, tail⟩ := costs ε ⟨hε, hε'⟩
    obtain ⟨C', k', n, h1, h2, h3, use⟩ := controlled phys hF (Cell.cell_even clocks) hB hJ hr
      hε small hK hC hk
    refine ⟨C', k', n, hC.trans h1, h2, h3, fun a T y u hT hu => ?_⟩
    have regular := lineInput.{u}.2.2 α hα Ω P N B clocks
    have le : (P.prod P) {ω | ¬ Controlled S (v 0) K C' k' n a T y u (f ω)} ≤
        (P.prod P) {ω | ¬ Interior.CostComparison S (v 0) F ε C k a T y u (f ω)} := by
      refine measure_mono_ae ?_
      filter_upwards [regular] with ω hω hbad hgood
      exact hbad (use a T y u (f ω) hT hu (lineInput.{u}.2.1 _ hω.1).1 hω.2 hgood)
    refine (ENNReal.toReal_mono (measure_ne_top _ _) le).trans ((tail T hT a y u hu).trans ?_)
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  exact ⟨main, ordinary_of_intervals phys main, pairs_of_intervals phys main⟩

end TetrominoDeposition.Shells
