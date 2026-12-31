/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SpatialTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma shifted_cost (hJ : 2 ≤ J) (hz : 0 ≤ Z) (he : 0 ≤ e) :
    0 ≤ e*(1+Z/J) ∧ e*(1+(Z+2)/J) ≤ 2*(e*(1+Z/J)) := by
  have hp : 0 < J := by linarith
  have h₁ := div_nonneg hz hp.le
  have h₂ := (div_le_one hp).mpr hJ
  rw [add_div Z]
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h₂ he,mul_nonneg he h₁]⟩

lemma test_leaf (hn : good n) (hd : exactDepth n) (hν : |ν| ≤ 1)
    (hs : (s:ℝ) ≤ 2) (hv : v w ≤ e) (he : 0 ≤ e)
    (hJ : 2 ≤ J) (hz : 0 ≤ Z) (ht : spatialTest n m v d ν J w e t s) :
    SlicePay n m v d ν Z w (e*(1+Z/J)) t (t+s) := by
  obtain ⟨h₁,h₂⟩ := shifted_cost hJ hz he
  have hp : 0 < J := by linarith
  have h₃ : e ≤ e*(1+Z/J) :=
    le_mul_of_one_le_right he (le_add_of_nonneg_right (div_nonneg hz hp.le))
  have hi (u l) (hu : t ≤ u) (hul : u ≤ l) (hl : l ≤ t+s) :
      segmentPay n m v d ν Z w (2048*(e*(1+Z/J))) u l := by
    intro x y k hk hm
    have h₄ := relative_end hν hs ⟨hu.trans hul,hl⟩ (hm _ (last_mem hul hk d ν))
    have h₅ := (extended_pay hn hd hu hul hl hk w).trans (ht _ (by linarith) y h₄)
    have h₆ : (l:ℝ) ≤ t+s := by simpa using (show (l:ℝ) ≤ ((t+s:Time):ℝ) from hl)
    have h₇ : 0 ≤ (s:ℝ)-((l:ℝ)-u) := by linarith only [h₆,show (t:ℝ) ≤ u from hu]
    have h₈ : (s:ℝ)-((l:ℝ)-u) ≤ 2 := by linarith only [hs,show (u:ℝ) ≤ l from hul]
    linarith only [h₁,h₂,h₃,h₅,mul_le_mul_of_nonneg_left hv h₇,
      mul_le_mul_of_nonneg_right h₈ he]
  exact ⟨test_whole hn hd hz ht,fun u hu => hi t u le_rfl hu.1 hu.2,
    fun u hu => hi u (t+s) hu.1 hu.2 le_rfl,
    fun u l hu hul hl => (hi u l hu hul hl).raise (by linarith)⟩

end Chord

end TetrominoDeposition.Cell
