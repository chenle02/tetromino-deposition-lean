/- Le Chen. T:line-variance. Book, Chapter 5. -/
module

public import TetrominoDeposition.LineVariance.TransferDepth
public import TetrominoDeposition.LineVariance.PoissonVarianceTarget
public import TetrominoDeposition.Ring.CountCondition

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Function Set
open scoped Topology

namespace TetrominoDeposition.LineVariance.Transfer

open Graphical TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {L : ℕ} [NeZero L] {t : Time}
  {N : Ω → Counts} {B : Ω → Marks}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
/-- Fixed-count variance uses the finite prefix, even on a zero-mass
fibre of the Poisson count. -/
lemma count_eq {Z : Ω → ℕ → Letter L} (hz : IID P (letterLaw L μ) Z) (n : ℕ) :
    variance (originColumn Z n) P = countVariance L μ n := by
  have mf : Measurable (fun ω (i : Fin n) => Z ω i.val) :=
    Measurable.of_eval fun _ => hz.1.eval
  have mp := (hz.prefix_law n).measurePreserving mf
  have me : Measurable (fun w : Fin n → Letter L => run (List.ofFn w) 0 0) :=
    measurable_of_countable _
  let F := fun w : Fin n → Letter L => run (List.ofFn w) 0 0
  let W := fun ω (i : Fin n) => Z ω i.val
  have e : originColumn Z n = fun ω => F (W ω) := by
    funext ω
    rw [originColumn,height,prefix_list]
  rw [e,countVariance]
  exact mp.variance_fun_comp (f := F) me.aemeasurable

/-- Total variance on exactly the stream and count used in the coupling.
In particular, the variance of the conditional mean is retained. -/
lemma mixture {K : Ω → ℕ} {Z : Ω → ℕ → Letter L}
    (ha : Admissible L μ) (mk : Measurable K) (hk : HasLaw K (poissonMeasure (L*t)) P)
    (hz : IID P (letterLaw L μ) Z) (hi : IndepFun K Z P) :
    variance (clockColumn Z K) P = poissonVariance L μ t := by
  have h2 := clockColumn_l2 ha hz mk hi hk
  refine (integral_condVar_add_variance_condExp mk.comap_le h2).symm.trans ?_
  unfold poissonVariance
  apply congrArg₂ (· + ·)
  · refine (integral_congr_ae (clockColumn_condVar ha hz mk hi h2)).trans ?_
    simp_rw [count_eq hz]
    exact hk.integral_comp (measurable_of_countable (countVariance L μ)).aestronglyMeasurable
  · refine (variance_congr (clockColumn_condExp ha hz mk hi h2)).trans ?_
    have he (n : ℕ) : (∫ w, originColumn Z n w ∂P) = expectedHeight L μ n :=
      prefix_integral hz n (fun H => H 0)
    simp_rw [he]
    exact (hk.measurePreserving mk).variance_fun_comp
      (measurable_of_countable (expectedHeight L μ)).aemeasurable

lemma coupled_variance (hL : 9 ≤ L) (h : CenteredLaw μ P N B L t) :
    variance (fun ω => coupledHeight L (N ω) (B ω) t) P = poissonVariance L μ t := by
  obtain ⟨mk,hk,hz,hi⟩ := h
  exact mixture (fits_width hL μ) mk hk hz hi

end TetrominoDeposition.LineVariance.Transfer
