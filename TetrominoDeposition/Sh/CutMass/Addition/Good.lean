/-
Le Chen. A3, Chapter 20. Countable depth tests for transferring goodness to a dominated
output. Adapted from Graphical/{Depth,Series,Ordered}.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.PartsTarget
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Shells.HistoryJoin.Read

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)

private lemma grid_meas (s r : Time) (J C : Finset ℤ)
    (k : ℕ) (x : ℤ) (m : ℕ) : MeasurableSet (ordered id s r J C k x m) := by
  have ho (p : ℤ × ℕ) : MeasurableSet (occupied id s r p) := by
    have hm : Measurable (binCount id s r p) := by
      unfold binCount delta
      have hh : Measurable (id : Counts → Counts) := measurable_id
      exact hh.eval.eval.sub hh.eval.eval
    exact hm (to_countable _).measurableSet
  induction k generalizing x m with
  | zero => simp [ordered]
  | succ k ih =>
    rw [ordered]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ =>
          (ho _).inter (ih _ _)

private def test (x : ℤ) (j k : ℕ) : Set Counts :=
  ⋃ l : ℕ, ⋂ m ≥ l, ordered id 0 (mesh 0 j m)
    (Finset.Icc 0 3) (Finset.Icc (-1) 4) (k+1) x m

private lemma test_exact {n : Counts} (hn : regular n) (x : ℤ) (j k : ℕ) :
    n ∈ test x j k ↔ chain n 0 (k+1) x (Ioc 0 j) := by
  rw [chain_series]
  refine Iff.trans ?_ (series_iff_grids (N := id) (ω := n) hn (show (0:Time) ≤ j from bot_le)).symm
  rw [eventually_atTop]
  simp only [test,mem_iUnion,mem_iInter]

/-- Only regularity is needed outside the coordinate sigma algebra. -/
lemma depth_read : ∃ E : Set Counts, MeasurableSet E ∧ ∀ n, regular n → (n ∈ E ↔ good n) := by
  refine ⟨⋂ x : ℤ, ⋂ j : ℕ, ⋃ k : ℕ, (test x j k)ᶜ,?_,?_⟩
  · exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun j =>
      MeasurableSet.iUnion fun k => (MeasurableSet.iUnion fun l =>
        MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => grid_meas _ _ _ _ _ _ _).compl
  intro n hn
  simp only [mem_iInter,mem_iUnion,mem_compl_iff,test_exact hn]
  constructor
  · intro h
    refine ⟨hn,fun s t _ x => ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_ge t
    obtain ⟨k,hk⟩ := h x m
    rw [chain_series] at hk
    refine ⟨k,fun he => hk ?_⟩
    rw [chain_series] at he
    exact series_widen he bot_le fun u hu => ⟨lt_of_le_of_lt bot_le hu.1,hu.2.trans hm⟩
  · exact fun h x j => h.2 0 j bot_le x

lemma good_of_density {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} (hn : Clocks P N)
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {M : Ω' → Counts} {D : ℝ}
    (hr : ∀ᵐ ω ∂Q, regular (M ω))
    (hd : ∀ U : Set Counts, MeasurableSet U → Q.real (M ⁻¹' U) ≤ D * P.real (N ⁻¹' U)) :
    ∀ᵐ ω ∂Q, good (M ω) := by
  obtain ⟨E,he,h⟩ := depth_read
  have h₁ : P.real (N ⁻¹' Eᶜ) = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (show ∀ᵐ ω ∂P, N ω ∈ E from
      (depth_and_good hn).2.mono fun _ ho => (h _ ho.1).mpr ho)
  have h₂ := hd _ he.compl
  rw [h₁,mul_zero] at h₂
  have h₃ : ∀ᵐ ω ∂Q, M ω ∈ E :=
    ae_iff.mpr (show Q (M ⁻¹' Eᶜ) = 0 by
      rw [← measureReal_eq_zero_iff]
      exact le_antisymm h₂ measureReal_nonneg)
  filter_upwards [hr,h₃] with ω hw he' using (h _ hw).mp he'

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
