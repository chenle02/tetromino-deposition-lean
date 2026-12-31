/-
Le Chen. Independent words before and after a cut, and the two endpoints. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SpeedGaps.FlatMean
public import TetrominoDeposition.Ring.SpeedGaps.Duplicate
public import TetrominoDeposition.Ring.SpeedGaps.Fresh
public import TetrominoDeposition.Ring.UpperLoss.Closure
public import TetrominoDeposition.Ring.ConditionalReturn.Interval

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.SpeedGaps

open Graphical Lift Returns
attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

/-- On separate records use a full-width prefix and a duplicated
half-width suffix. Each belongs to the same interval as in the book. -/
def cut (L : ℕ) [NeZero L] (N : Ω → Counts) (M : Ω → Cell.Bits)
    (t b : Time) (p : Ω × Ω) : ℝ :=
  peak (run (sliceWord (2*L) (N p.1) (M p.1) 0 t ++
    doubled (sliceWord L (N p.2) (M p.2) t b)) 0)

lemma slice_length (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M) (s t : Time) :
    Integrable (fun ω => ((sliceWord L (N ω) (M ω) s t).length : ℝ)) P := by
  have hk := (colourRanks_law L hm).1
  have hi := (poisson_memLp hk.eval (total_law L hm.1 t)).integrable one_le_two
  have mf : Measurable (fun u : List (Letter L) => (u.length : ℝ)) :=
    measurable_of_countable _
  refine hi.mono' (mf.comp (slice_meas L hm s t)).aestronglyMeasurable ?_
  filter_upwards with ω
  change ‖((sliceWord L (N ω) (M ω) s t).length : ℝ)‖ ≤ (total (sites L (N ω)) t : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
  simp [sliceWord, word]

lemma cut_integrable (hm : MarkedClocks α P N M)
    (fit : ∀ w : List (Letter (2*L)), Fits w) (t b : Time) :
    Integrable (cut L N M t b) (P.prod P) := by
  let U := fun ω => sliceWord (2*L) (N ω) (M ω) 0 t
  let W := fun ω => sliceWord L (N ω) (M ω) t b
  let F := fun p : List (Letter (2*L)) × List (Letter L) => peak (run (p.1 ++ doubled p.2) 0)
  have mp : Measurable (fun p : Ω × Ω => (U p.1, W p.2)) :=
    ((slice_meas (2*L) hm 0 t).comp measurable_fst).prodMk
      ((slice_meas L hm t b).comp measurable_snd)
  have mc : Measurable (cut L N M t b) := by
    change Measurable (F ∘ fun p : Ω × Ω => (U p.1, W p.2))
    exact (measurable_of_countable F).comp mp
  have hi := ((slice_length (2*L) hm 0 t).comp_fst P).add
    (((slice_length L hm t b).comp_snd P).const_mul 2)
  refine (hi.const_mul 4).mono' mc.aestronglyMeasurable ?_
  filter_upwards with p
  let w := U p.1 ++ doubled (W p.2)
  change ‖peak (run w 0)‖ ≤ 4 * (((U p.1).length : ℝ) + 2 * (W p.2).length)
  have hn : 0 ≤ peak (run w 0) := (run_grows (fit w) 0 0).trans (le_peak _ _)
  obtain ⟨x, hx⟩ := peak_attained (run w 0)
  rw [Real.norm_eq_abs, abs_of_nonneg hn, hx]
  simpa only [w, List.length_append, doubled_length, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] using run_bound (fit w) x

lemma cut_start (hm : MarkedClocks α P N M) (hL : 3 ≤ L)
    (fit : ∀ w : List (Letter (2*L)), Fits w) (b : Time) :
    (∫ p, cut L N M 0 b p ∂P.prod P) = flatMean L P N M b := by
  let F := fun ω => peak (run (word L (N ω) (M ω) b) 0)
  have he : cut L N M 0 b =ᵐ[P.prod P] fun p => F p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (UpperLoss.total_zero hm L)] with p hp
    rw [cut, slice_self, List.nil_append, sliceWord, hp, List.drop_zero]
    exact doubled_peak hL _ (word_cells L _ _ b) (Returns.word_fits hL _ _ b) (fit _)
  rw [integral_congr_ae he, integral_fun_snd, probReal_univ, one_smul]
  rfl

lemma cut_end (hm : MarkedClocks α P N M) (L : ℕ) [NeZero L] (b : Time) :
    (∫ p, cut L N M b b p ∂P.prod P) = flatMean (2*L) P N M b := by
  let F := fun ω => peak (run (word (2*L) (N ω) (M ω) b) 0)
  have he : cut L N M b b =ᵐ[P.prod P] fun p => F p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (UpperLoss.total_zero hm (2*L))] with p hp
    rw [cut, slice_self, doubled, List.flatMap_nil, List.append_nil, sliceWord, hp, List.drop_zero]
  rw [integral_congr_ae he, integral_fun_fst, probReal_univ, one_smul]
  rfl

end TetrominoDeposition.Ring.SpeedGaps
