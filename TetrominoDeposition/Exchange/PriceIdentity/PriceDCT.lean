/-
Le Chen. Nonnegative sandwich bounds and dominated convergence in expectation for the
truncated price integral remainder, along natural h.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentity.PriceLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

lemma price_rem_nonneg_le (x h : ℝ) (hh : 0 ≤ h) :
    0 ≤ (∫ b in Set.Icc (-h) h, max (x - b) 0) - h ^ 2 / 2 - h * x ∧
    (∫ b in Set.Icc (-h) h, max (x - b) 0) - h ^ 2 / 2 - h * x ≤ (1/2 : ℝ) * x ^ 2 := by
  rw [price_pos_part_Icc_eq_rem x h hh]
  have h0 := price_pos_part_sq_le x h hh
  have h1 : 0 ≤ (max (|x| - h) 0) ^ 2 := sq_nonneg _
  constructor <;> nlinarith

lemma price_pos_part_seq_tendsto (x : ℝ) :
    Filter.Tendsto (fun h : ℕ => (∫ b in Set.Icc (-(h : ℝ)) (h : ℝ), max (x - b) 0) -
      (h : ℝ) ^ 2 / 2 - (h : ℝ) * x) Filter.atTop (nhds ((1/2 : ℝ) * x ^ 2)) := by
  have hR := price_pos_part_tendsto x
  have hcomp := hR.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Filter.Tendsto.congr' _ hcomp
  apply Filter.Eventually.of_forall
  intro h
  rfl

lemma price_rem_expect_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X)
    (hXsq : Integrable (fun ω => (X ω) ^ 2) P) :
    Filter.Tendsto (fun h : ℕ => ∫ ω, ((∫ b in Set.Icc (-(h : ℝ)) (h : ℝ), max (X ω - b) 0) -
        (h : ℝ) ^ 2 / 2 - (h : ℝ) * X ω) ∂P)
      Filter.atTop (nhds (∫ ω, (1/2 : ℝ) * (X ω) ^ 2 ∂P)) := by
  have hbound : Integrable (fun ω => (1/2 : ℝ) * (X ω) ^ 2) P := hXsq.const_mul (1/2 : ℝ)
  have hIm (h : ℕ) : Measurable (fun ω : Ω => ∫ b in Set.Icc (-(h : ℝ)) (h : ℝ), max (X ω - b) 0) := by
    let A : Set (Ω × ℝ) := (Prod.snd : Ω × ℝ → ℝ) ⁻¹' Set.Icc (-(h : ℝ)) (h : ℝ)
    have hA : MeasurableSet A := measurableSet_Icc.preimage measurable_snd
    have hg : Measurable (fun p : Ω × ℝ => max (X p.1 - p.2) 0) :=
      ((hXm.comp measurable_fst).sub measurable_snd).max measurable_const
    have hgi : Measurable (A.indicator (fun p : Ω × ℝ => max (X p.1 - p.2) 0)) :=
      Measurable.indicator hg hA
    have hfun : (A.indicator (fun p : Ω × ℝ => max (X p.1 - p.2) 0)) =
        (Function.uncurry (fun ω : Ω => fun b : ℝ =>
          (Set.Icc (-(h : ℝ)) (h : ℝ)).indicator (fun b => max (X ω - b) 0) b)) := by
      funext p
      dsimp only [Function.uncurry]
      by_cases hb : p.2 ∈ Set.Icc (-(h : ℝ)) (h : ℝ) <;> simp [A, Set.indicator_apply, hb]
    have hm : Measurable (Function.uncurry (fun ω : Ω => fun b : ℝ =>
        (Set.Icc (-(h : ℝ)) (h : ℝ)).indicator (fun b => max (X ω - b) 0) b)) := by
      rw [← hfun]
      exact hgi
    have hsm : StronglyMeasurable (Function.uncurry (fun ω : Ω => fun b : ℝ =>
        (Set.Icc (-(h : ℝ)) (h : ℝ)).indicator (fun b => max (X ω - b) 0) b)) := hm.stronglyMeasurable
    have hi := hsm.integral_prod_right (ν := (volume : Measure ℝ))
    have hval : (fun ω : Ω => ∫ b : ℝ, (Set.Icc (-(h : ℝ)) (h : ℝ)).indicator
        (fun b => max (X ω - b) 0) b) =
        (fun ω : Ω => ∫ b in Set.Icc (-(h : ℝ)) (h : ℝ), max (X ω - b) 0) := by
      funext ω
      exact MeasureTheory.integral_indicator measurableSet_Icc
    rw [← hval]
    exact hi.measurable
  apply Filter.Tendsto.congr' _ (tendsto_integral_of_dominated_convergence
    (fun ω => (1/2 : ℝ) * (X ω) ^ 2)
    (fun h => by
      have hm := hIm h
      have hs : Measurable (fun ω => (h : ℝ) ^ 2 / 2 + (h : ℝ) * X ω) := by fun_prop
      have hsub : Measurable (fun ω : Ω => (∫ b in Set.Icc (-(h : ℝ)) (h : ℝ), max (X ω - b) 0) -
          (h : ℝ) ^ 2 / 2 - (h : ℝ) * X ω) := (hm.sub (by fun_prop)).sub (by fun_prop)
      exact hsub.aestronglyMeasurable)
    hbound
    (fun h => Filter.Eventually.of_forall fun ω => by
      have hh := price_rem_nonneg_le (X ω) (h : ℝ) (Nat.cast_nonneg h)
      rw [Real.norm_of_nonneg hh.1]
      exact hh.2)
    (Filter.Eventually.of_forall fun ω => price_pos_part_seq_tendsto (X ω)))
  apply Filter.Eventually.of_forall
  intro h
  rfl

end TetrominoDeposition.Exchange.PriceIdentity
