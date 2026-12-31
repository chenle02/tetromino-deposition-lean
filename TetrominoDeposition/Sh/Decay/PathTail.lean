/-
Le Chen. T:sh-order. E:sh-scales-6 (PathTail): in a duration r back from the output
zero, the best reward and the distance of a reachable input have an exponential tail. Book,
Chapter 20. A path of k decisions needs k ordered rings, so both quantities are at most the
depth of the search from zero (Sh.choice_bound), and the depth has the exponential moments of
a Poisson count of mean 3r (Cell.twoSearches).
-/
module

public import TetrominoDeposition.Sh.AnchorDecayTarget
public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Cell.DepthClosure
public import TetrominoDeposition.Cell.ScoreFieldLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Decay

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- The search from zero back to age r passes depth z with probability at most e^(9r-z). -/
lemma search_tail (hN : Clocks P N) (r : Time) (z : ℝ) :
    P.real {ω | z < depth (N ω) 0 (initialWindow r) .output} ≤ Real.exp (9 * r - z) := by
  let D := fun ω => (depth (N ω) 0 (initialWindow r) .output : ℝ)
  have e := ((twoSearches.2 Ω P N hN).1 .output {0} {-1,0,1} 0 r bot_le 0).2.2.2.2 1
  have hc : ((({0} : Finset ℤ).card : ℝ) * (({-1,0,1} : Finset ℤ).card : ℝ) *
      ((r : ℝ) - (0 : Time))) = 3 * r := by
    rw [show ({0} : Finset ℤ).card = 1 by decide, show ({-1,0,1} : Finset ℤ).card = 3 by decide]
    norm_num
  rw [hc] at e
  have hi : Integrable (fun ω => Real.exp (1 * D ω)) P := e.1
  have hb : (∫ ω, Real.exp (1 * D ω) ∂P) ≤ Real.exp (Real.exp 1 * (3 * r)) := e.2
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (Real.exp_pos (1 * D ω)).le) hi (Real.exp z)
  have h1 : P.real {ω | z < D ω} ≤ P.real {ω | Real.exp z ≤ Real.exp (1 * D ω)} := by
    refine measureReal_mono fun ω hω => ?_
    have h : z < D ω := hω
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (Real.exp 1 * (3 * r)) ≤ Real.exp (9 * r) := by
    refine Real.exp_le_exp.2 ?_
    have := Real.exp_one_lt_d9
    nlinarith [r.coe_nonneg]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos z), mul_comm]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos z).le).trans (hm.trans (hb.trans h2))

/-- **E:sh-scales-6**, with C = 18 and c = 1/2. -/
theorem pathTail : PathTail.{u} := by
  refine ⟨18, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro Ω _ P _ N hN r z hz
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((search_tail hN r z).trans ?_)
  · filter_upwards [search_event hN] with ω h hω
    obtain ⟨x, q, hq, hx⟩ := hω
    have hb := choice_bound (W := initialWindow r) (side := .output) (z := 0) (i := x)
      h.1 h.2 ⟨zero_le_one, le_rfl⟩ (by
        simpa [EndFixed.start, EndFixed.finish, initialWindow] using hq)
    have hd : |(x : ℝ)| ≤ depth (N ω) 0 (initialWindow r) .output := by exact_mod_cast hb.1
    exact hx.elim (fun h => h.trans_le hb.2) (fun h => h.trans_le hd)
  · have hr := r.coe_nonneg
    have h : Real.exp (9 * r - z) ≤ Real.exp (-(1 / 2 * z)) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (-(1 / 2 * z))]

end TetrominoDeposition.Sh.Decay
