/-
Le Chen. Integrability of the gap for an arbitrary incoming profile. Book L:rc-apart, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.Apart.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Rewards
public import TetrominoDeposition.Ring.Extremes
public import TetrominoDeposition.Ring.Relative
public import TetrominoDeposition.Ring.PoissonBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Separation

open Graphical Lift

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {L : ℕ} [NeZero L] {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {Q : Measure S} {N : Ω → Counts} {M : Ω → Cell.Bits}
  {α : unitInterval} {r : Time} {w : S → List (Letter L)} {h : S → Surface L}

lemma run_pair_meas (L : ℕ) [NeZero L] :
    Measurable (fun p : List (Letter L) × Surface L => run p.1 p.2) :=
  measurable_from_prod_countable_right fun u => run_meas u

lemma fits_of_law (hL : 6 ≤ L)
    (hw : IdentDistrib w (fun ω => word L (N ω) (M ω) r) Q P) :
    ∀ᵐ ξ ∂Q, Fits (w ξ) :=
  hw.symm.ae_snd (p := Fits) (to_countable _).measurableSet
    (Eventually.of_forall fun ω => Returns.word_fits (by omega) (N ω) (M ω) r)

variable [IsProbabilityMeasure P]

lemma length_integrable (hm : MarkedClocks α P N M)
    (hw : IdentDistrib w (fun ω => word L (N ω) (M ω) r) Q P) :
    Integrable (fun ξ => ((w ξ).length : ℝ)) Q := by
  have m : Measurable (fun ω => total (sites L (N ω)) r) :=
    (measurable_pi_apply r).comp ((total_meas L).comp ((sites_meas L).comp hm.1.1))
  have hl := hw.comp (measurable_of_countable (fun u : List (Letter L) => (u.length : ℝ)))
  refine hl.integrable_iff.mpr ?_
  simpa only [comp_def,word,List.length_map,List.length_range] using
    (poisson_memLp m (total_law L hm.1 r)).integrable one_le_two

/-- A common vertical offset cancels from the gap. The only incoming
moment needed is the mean of the full range. -/
lemma distance_integrable (hm : MarkedClocks α P N M) (hL : 6 ≤ L)
    (hw : IdentDistrib w (fun ω => word L (N ω) (M ω) r) Q P)
    (hh : AEMeasurable h Q) (hz : Integrable (fun ξ => peak (h ξ) - low (h ξ)) Q)
    (x y : ZMod L) :
    Integrable (fun ξ => |run (w ξ) (h ξ) x - run (w ξ) (h ξ) y|) Q := by
  have ma : AEMeasurable (fun ξ => run (w ξ) (h ξ)) Q :=
    (run_pair_meas L).comp_aemeasurable (hw.aemeasurable_fst.prodMk hh)
  have mc (i : ZMod L) : AEMeasurable (fun ξ => run (w ξ) (h ξ) i) Q :=
    (measurable_pi_apply i).comp_aemeasurable ma
  apply Integrable.abs
  refine (hz.add ((length_integrable hm hw).const_mul 4)).mono'
    ((mc x).sub (mc y)).aestronglyMeasurable ?_
  filter_upwards [fits_of_law hL hw] with ξ hf
  change ‖run (w ξ) (h ξ) x - run (w ξ) (h ξ) y‖ ≤
    peak (h ξ) - low (h ξ) + 4 * ((w ξ).length : ℝ)
  have lo (i : ZMod L) := (low_le (h ξ) i).trans (run_grows hf (h ξ) i)
  have hi (i : ZMod L) : run (w ξ) (h ξ) i ≤ 4 * ((w ξ).length : ℝ) + peak (h ξ) := by
    refine (run_compare hf (h ξ) 0 (peak (h ξ)) ?_ i).trans
      (add_le_add (run_bound hf i) le_rfl)
    intro j
    simpa using le_peak (h ξ) j
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [lo x,lo y,hi x,hi y]

end TetrominoDeposition.Ring.Separation
