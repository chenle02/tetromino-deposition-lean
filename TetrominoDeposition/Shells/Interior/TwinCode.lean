/-
Le Chen. Integer step records and summable weights for the complete record count. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinSubset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab)
open Variables (Scales)

open Diameter (binWeight bin_weight)

def twinCode (m : ℕ) (b : ℕ → ℤ) (j : Fin m) := b (j.val+1) - b j

def twinRead {m : ℕ} (i : ℤ) (d : Fin m → ℤ) (n : ℕ) : ℤ :=
  i + ∑ j ∈ Finset.range n, if h : j < m then d ⟨j,h⟩ else 0

lemma twinRead_code (m : ℕ) (b : ℕ → ℤ) {n : ℕ} (hn : n < m) :
    twinRead (b 0) (twinCode m b) n = b n := by
  have he := Finset.sum_congr (s₁ := Finset.range n) rfl
    (f := fun j => if h : j < m then twinCode m b ⟨j,h⟩ else 0)
    (g := fun j => b (j+1)-b j)
    (fun j hj => dite_eq_left ((Finset.mem_range.mp hj).trans hn))
  rw [twinRead,he,Finset.sum_range_sub,add_sub_cancel]

lemma twinCode_variation (m : ℕ) (b : ℕ → ℤ) :
    ∑ j, |(twinCode m b j:ℝ)| = variation m b := by
  unfold variation
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [twinCode,jumpSize,Int.cast_sub]

lemma twin_weight {U : ℝ} (hu : 0 < U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ (m : ℕ) (s : Finset (Fin m → ℤ)),
      (∀ d ∈ s, ∑ j, |(d j:ℝ)| ≤ U*m) →
        (∑ _d ∈ s, r^m) ≤ Real.exp (-(m:ℝ)) := by
  obtain ⟨K,hK,hw⟩ := bin_weight (τ := 1) (C := 1) zero_lt_one zero_lt_one
  refine ⟨Real.exp (-(K+U/8)),Real.exp_pos _,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)),?_⟩
  intro m s hs
  refine (Finset.sum_le_sum ?_).trans (hw m s)
  intro d hd
  simp only [binWeight,mul_one,neg_one_mul]
  rw [← Real.exp_natCast_mul,← Real.exp_sum,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div,
    Real.exp_le_exp]
  linarith only [hs d hd]

lemma twin_union {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Countable ι] (E : ι → Set Ω) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ s : Finset ι, ∑ j ∈ s, μ.real (E j) ≤ c) :
    μ.real (⋃ j, E j) ≤ c := by
  have h : (∑' j, μ (E j)) ≤ ENNReal.ofReal c := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun s => ?_
    have hh := ENNReal.ofReal_le_ofReal (hs s)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at hh
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_iUnion_le E).trans h)).trans_eq (ENNReal.toReal_ofReal hc)

end TetrominoDeposition.Shells.Interior
