/-
Le Chen. T:sh-order. Bound short waits on large boxes by the switch integral. Book,
Chapter 20. Adapted from Cell.PricesWaitPay for the square turn and cut tests.
-/
module

public import TetrominoDeposition.Sh.Lower.WaitLine
public import TetrominoDeposition.Sh.Lower.Short
public import TetrominoDeposition.Sh.Contacts.OnFull
public import TetrominoDeposition.Cell.PricesWaitPay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.Lower

open Graphical
open Cell (fieldOf clocks_meas)
open Cell.Competition (boxRows measure_often)

/-- At each time in the window, frequent occurrence on boxes implies
the line event on good clocks. Only the box events need to be measurable. -/
lemma short_line (hd : MoveDuality) (hg : MoveGain)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) {n : ℕ} (hy : 1 ≤ n) (a : ℤ) (Δ r t : Time)
    {M : ℝ≥0∞}
    (hM : (∫⁻ s in Ioc (r:ℝ) (t:ℝ), P {ω | lineTie (N ω) t s.toNNReal n a Δ}) < M) :
    ∀ᶠ q : ℕ in atTop, P {ω | boxRows N (fun _ => full) q ω ∈ shortSet q n a Δ r t} ≤
      2 * M := by
  have hm := Contacts.mark_full h
  let E : ℕ → Set (ℝ × Ω) := fun q => {z | waitTie (Finset.Icc (-q : ℤ) q) n a Δ t
    (fieldOf (N z.2) full) z.1.toNNReal}
  have hE : ∀ q, MeasurableSet (E q) := fun q =>
    (((clocks_meas hm).comp measurable_snd).prodMk
      (measurable_real_toNNReal.comp measurable_fst)) (waitTie_set _ n a Δ t)
  let ν := (volume.restrict (Ioc (r:ℝ) (t:ℝ))).prod P
  have hT : MeasurableSet {z | ∃ᶠ q : ℕ in atTop, z ∈ E q} := by
    simp only [frequently_atTop, ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q =>
      (MeasurableSet.const (q ≥ m)).inter (hE q)
  have hν : ν {z | ∃ᶠ q : ℕ in atTop, z ∈ E q} < M := by
    refine lt_of_le_of_lt ?_ hM
    rw [Measure.prod_apply hT]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => measure_mono_ae ?_
    filter_upwards [(depth_and_good h).2] with ω hω hf
    exact wait_line hd hω (Real.toNNReal_le_iff_le_coe.2 hs.2) hy hf
  filter_upwards [measure_often ν hE hν] with q hq
  have hy' : (1:ℤ) ≤ n := by exact_mod_cast hy
  have sh := short_price hd hg hm hy' q a Δ r t
  rw [show ((1:unitInterval):ℝ) = 1 from rfl, ENNReal.ofReal_one,mul_one] at sh
  refine sh.trans (mul_le_mul' le_rfl ?_)
  refine le_trans (le_of_eq ?_) hq.le
  rw [Measure.prod_apply (hE q)]
  rfl

end TetrominoDeposition.Sh.Lower
