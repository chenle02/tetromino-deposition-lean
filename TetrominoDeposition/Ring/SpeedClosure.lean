/-
Le Chen. The two clocks at fixed width. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.ModelClosure
public import TetrominoDeposition.Ring.SearchClosure
public import TetrominoDeposition.Ring.IndexBound
public import TetrominoDeposition.Ring.CountLimit
public import TetrominoDeposition.Ring.RateChange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {Z : Ω → ℕ → Letter L}

omit [NeZero L] in
/-- The integer-time means are bounded by the candidate speed and
converge to it along the positive integers. -/
lemma speed_sup {H : Time → Ω → Surface L} {v : ℝ}
    (he : ColumnsLimit P H (fun t => (t : ℝ)) v)
    (hb : ∀ t : Time, (∫ ω, H t ω 0 / t ∂P) ≤ v) :
    ringSpeed P H = v := by
  let f (m : ℕ) := (∫ ω, H ((m+1 : ℕ) : Time) ω 0 ∂P) / ((m+1 : ℕ) : ℝ)
  have ha (m : ℕ) : f m ≤ v := by
    simpa only [f,integral_div,NNReal.coe_natCast] using hb ((m+1 : ℕ) : Time)
  have hu : v ∈ upperBounds (range f) := by rintro _ ⟨m,rfl⟩; exact ha m
  have ht : Tendsto f atTop (𝓝 v) := by
    have hg : Tendsto (fun m : ℕ => ((m+1 : ℕ) : Time)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [f,comp_def,integral_div,NNReal.coe_natCast] using
      (mean_of_l1 (he.2 0).1 (he.2 0).2).comp hg
  exact le_antisymm (csSup_le (range_nonempty f) hu)
    (le_of_tendsto ht (Eventually.of_forall fun m => le_csSup ⟨v,hu⟩ (mem_range_self m)))

lemma clock_limit (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    {N : Ω → Counts} (hn : Clocks P N) (hi : IndepFun (total ∘ (sites L ∘ N)) Z P)
    (hs : ∀ t, Statistics P (fun ω => height (Z ω) (total (sites L (N ω)) t))) :
    let H := fun t ω => height (Z ω) (total (sites L (N ω)) t)
    let v := (L : ℝ) * launchSpeed L μ
    ringSpeed P H = v ∧ ColumnsLimit P H (fun t => (t : ℝ)) v := by
  let H := fun t ω => height (Z ω) (total (sites L (N ω)) t)
  let v := (L : ℝ) * launchSpeed L μ
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) (unit_speed ha h).1
  have hx (x : ZMod L) (t : Time) : Integrable (fun ω => H t ω x) P :=
    ((hs t).2.2.1 x).integrable one_le_two
  have hb (x) (t : Time) : (∫ ω, H t ω x / t ∂P) ≤ v :=
    clock_ratio_upper ha h hn hi x t (hx x t)
  have ht := (count_limit ha h).clock_ae (K := total ∘ (sites L ∘ N)) (total_limit L hn)
  have he : ColumnsLimit P H (fun t => (t : ℝ)) v := by
    refine ⟨ht,fun x => ?_⟩
    have hi' (t : Time) : Integrable (fun ω => H t ω x / t) P := (hx x t).div_const _
    refine ⟨hi',mean_limit hv hi' ?_ (hb x) ?_⟩
    · filter_upwards [h.fits_ae ha] with ω hw t
      exact div_nonneg (run_grows (hw _) 0 x) t.coe_nonneg
    · filter_upwards [ht] with ω hw b hb'
      exact (hw x).eventually (lt_mem_nhds hb')
  exact ⟨speed_sup he (hb 0),he⟩

theorem fixedSpeeds.{u} : FixedSpeeds.{u} := by
  intro L _ μ _ ha v S _ P _
  refine ⟨fun _ hz => (count_limit ha hz).rescale,?_⟩
  intro N B A h hA
  obtain ⟨_,_,_,_,_,hz,hi,hs⟩ := hA
  exact clock_limit ha hz h.1 hi (fun t => (hs t).2.2)

end TetrominoDeposition.Ring
