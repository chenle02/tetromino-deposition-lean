/-
Le Chen. Integration of the joint exceedance bound at all thresholds. Book, Chapter 15. We
integrate the equivalent minimum formula for an absolute difference.
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.MeetBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X Y : Ω → ℝ}

lemma tails (hx : Integrable X P) (hn : 0 ≤ᵐ[P] X) :
    IntegrableOn (fun z => P.real {ω | z < X ω}) (Ioi (0:ℝ)) ∧
    (∫ z in Ioi (0:ℝ), P.real {ω | z < X ω}) = ∫ ω, X ω ∂P := by
  have hm : Measurable (fun z => P {ω | z < X ω}) :=
    Antitone.measurable fun _ _ h => measure_mono fun _ hw => h.trans_lt hw
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable ?_,
    (hx.integral_eq_integral_meas_lt hn).symm⟩
  rw [← lintegral_eq_lintegral_meas_lt P hn hx.aemeasurable]
  exact hx.lintegral_lt_top.ne

lemma abs_mean (hx : Integrable X P) (hy : Integrable Y P) :
    (∫ ω, |Y ω - X ω| ∂P) = (∫ ω, X ω ∂P) + (∫ ω, Y ω ∂P) -
      2 * ∫ ω, min (X ω) (Y ω) ∂P := by
  have h : Integrable (fun ω => min (X ω) (Y ω)) P := hx.inf hy
  rw [← integral_add hx hy,← integral_const_mul,← integral_sub (show Integrable (fun w => X w + Y w) P from hx.add hy) (h.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with ω
  change |Y ω - X ω| = X ω + Y ω - 2 * min (X ω) (Y ω)
  rcases le_total (X ω) (Y ω) with he|he
  · rw [min_eq_left he,abs_of_nonneg (sub_nonneg.mpr he)]
    ring
  · rw [min_eq_right he,abs_of_nonpos (sub_nonpos.mpr he)]
    ring

variable [IsProbabilityMeasure P]

lemma symmetrize (hx : Integrable X P) :
    (∫ ω, |X ω - ∫ w, X w ∂P| ∂P) ≤
      (∫ p, |X p.1 - X p.2| ∂P.prod P) := by
  have h : Integrable (fun p => |X p.1 - X p.2|) (P.prod P) :=
    ((hx.comp_fst P).sub (hx.comp_snd P)).abs
  rw [integral_prod _ h]
  apply integral_mono (hx.sub (integrable_const _)).abs h.integral_prod_left
  intro ω
  have hb := abs_integral_le_integral_abs (μ:=P) (f:=fun w => X ω - X w)
  rw [integral_sub (integrable_const _) hx,integral_const,probReal_univ,one_smul] at hb
  exact hb

lemma independent (hx : Integrable X P) :
    (∫ ω, |X ω - ∫ w, X w ∂P| ∂P) ≤
      (∫ ω, X ω ∂P) + (∫ ω, X ω ∂P) -
      2 * ∫ p, min (X p.1) (X p.2) ∂P.prod P := by
  have h := symmetrize hx
  have e := abs_mean (hx.comp_fst P) (hx.comp_snd P)
  simp only [integral_fun_fst,integral_fun_snd,probReal_univ,one_smul,abs_sub_comm] at e
  exact h.trans_eq (by simpa only [abs_sub_comm] using e)

end TetrominoDeposition.Cell.MeetBound
