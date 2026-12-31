/-
Le Chen. Square IV.2. Frequency of failed radii for original clocks. Book, Chapter 20. The
count estimate uses Exchange.bandCountSupply and the measurable filter argument of
Shells.Variables.Excess.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Preparation
public import TetrominoDeposition.Exchange.OptionsBandCount
public import TetrominoDeposition.Shells.Variables.Counting
public import TetrominoDeposition.Shells.Variables.Restrictions

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Cell (Copies AxisZ RecordZ)
open Shells Shells.Variables Exchange

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Graphical.Counts} {U : Readers} {d e r Z ε J n : ℝ}

lemma value_measurable (hm : ∀ I j, Measurable (U 1 I j)) (I : Band) (j : ℕ) :
    Measurable (value U 1 I j) :=
  (hm I j).comp (band_meas I)

lemma tests_measurable (hm : ∀ I j, Measurable (U 1 I j)) (r Z : ℝ) (j : ℕ) :
    MeasurableSet (good U r Z 1 j) := by
  unfold good
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun I => measurableSet_le (value_measurable hm I j) measurable_const

lemma excess_measurable (hm : ∀ I j, Measurable (U 1 I j)) :
    MeasurableSet (excess U r Z 1 d e n ε) := by
  let R := indices d e n
  have h : Measurable fun z => (R.filter (fun j => z ∉ good U r Z 1 j)).card := by
    simp only [Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
      (tests_measurable hm r Z j).compl measurable_const measurable_const
  exact measurableSet_lt measurable_const
    ((measurable_of_countable (f := fun k : ℕ => (k : ℝ))).comp h)

lemma indices_eventually (hd : 0 < d) (hde : d < e) :
    ∀ᶠ n : ℝ in atTop, (indices d e n).Nonempty := by
  let a := (e-d)/Real.log 2
  have ha : 0 < a := div_pos (sub_pos.mpr hde) (Real.log_pos (by norm_num))
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1/a))] with n hn h
  have h' := (div_lt_iff₀' ha).mp h
  have hp := lt_of_lt_of_le (sub_pos.mpr h') (indices_size hd hde hn)
  exact Finset.card_pos.mp (by exact_mod_cast hp)

theorem original_frequency (h : Graphical.Clocks P N)
    (hm : ∀ I j, Measurable (U 1 I j)) (hr : 0 < r)
    (he : Exponential (pairLaw (halfLaw P N)) U)
    (hd : 0 < d) (hde : d < e) (hε : 0 < ε) (hJ : 0 < J) :
    ∃ Z L : ℝ, 1 ≤ Z ∧ 0 < L ∧ ∀ᶠ n : ℝ in atTop,
      (pairLaw (halfLaw P N)).real (excess U r Z 1 d e n ε) ≤ L*n^(-J) := by
  have := half_prob h
  obtain ⟨C,c,hC,hc,ht⟩ := he
  obtain ⟨Z,L,hZ,hL,hb⟩ := bandCountSupply.{0} C c r d e ε J hC hc hr hd hde hε hJ
  have hi : iIndepFun (fun I z j => value U 1 I j z) (pairLaw (halfLaw P N)) :=
    (bands_independent (marked h)).comp (fun I x j => U 1 I j x)
      (fun I => Measurable.of_eval (hm I))
  refine ⟨Z,L,hZ,hL,?_⟩
  filter_upwards [hb] with n hn
  have ht' (I : Band) (j : ℕ) (y : ℝ) (hy : 1 ≤ y) :
      (pairLaw (halfLaw P N)).real {z | y < value U 1 I j z} ≤ C * Real.exp (-c*y) :=
    by
      apply le_trans _ (ht 1 le_rfl I y hy)
      exact measureReal_mono fun _ hx => ⟨j,hx⟩
  have hh := hn Copies (pairLaw (halfLaw P N)) (value U 1) (value_measurable hm) hi ht' Z le_rfl
  simp only [excess,good,test,Set.mem_ofPred_eq,not_forall,not_le]
  exact hh

end TetrominoDeposition.Sh.AnchorShell
