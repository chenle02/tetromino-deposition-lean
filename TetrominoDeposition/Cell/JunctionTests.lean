/-
Le Chen. The junction on a maximizing path. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JunctionTarget
public import TetrominoDeposition.Cell.ShortGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Junction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u ν p q R A S W w L : ℝ}

/-- At most three tests. Distinctness is unnecessary. -/
def tests (g : ℝ → ℝ) (a u L S : ℝ) : Finset ℝ :=
  insert u (levelPair g a u L S 1)

lemma tests_card (g : ℝ → ℝ) (a u L S : ℝ) :
    (tests g a u L S).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (by simp)) 1)

lemma test_slopes (hv : ConvexOn ℝ univ g) (he : ∀ y, g (-y) = g y)
    (hw : |u| < a) (hl : 0 < L) (hs : 0 < S)
    (hr : 10000 ≤ R) (hn : supportedAt g u ν) (hi : w ∈ tests g a u L S) :
    rangeSlope g a u L S R w := by
  have hp : 1 ≤ R := by linarith
  rcases Finset.mem_insert.mp hi with rfl|hy
  · exact own_slope hv he hw hl hs hp
  exact (level_pair hv he hw hl hs hr hn le_rfl (one_le_pow₀ hp)).1 w hy

lemma distance (hv : ConvexOn ℝ univ g) (he : ∀ y, g (-y) = g y)
    (hw : |u| < a) (hl : 0 < L) (hs : 0 < S) (hn : supportedAt g u ν)
    {e y : ℝ} (hg : ∀ w ∈ tests g a u L S, tiltGain g u w L y ≤ e) :
    S/2 * (|y-ν*L|/width g a L u S) ≤ S/2 + e := by
  have h₀ := hg u (Finset.mem_insert_self _ _)
  have hp : 0 ≤ e := by simpa [tiltGain] using h₀
  let D := 1+2*e/S
  have hd : 0 < D := by unfold D; positivity
  have ht := (level_pair hv he hw hl hs (le_refl 10000) hn le_rfl
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10000))).2 (ν*L+(y-ν*L)/D)
      (fun w h => short_gain hn hl.le le_rfl hp hs (hg w (Finset.mem_insert_of_mem h)))
  rw [one_mul] at ht
  have hm := supported_mem hn hl.le hs.le a
  have h₁ := width_pair hv he hw hl hs hm ht
  have h₂ := width_pair hv he hw hl hs ht hm
  have hb : |(y-ν*L)/D| ≤ width g a L u S :=
    abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  rw [abs_div,abs_of_pos hd] at hb
  have hw' := (div_pos hs ((abs_nonneg _).trans_lt hw)).trans_le (width_lower hv he hw hl hs)
  have hm' : |y-ν*L|/width g a L u S ≤ D :=
    (div_le_iff₀ hw').mpr (by rw [mul_comm D]; exact (div_le_iff₀ hd).mp hb)
  calc
    _ ≤ S/2*D := by gcongr
    _ = _ := by unfold D; field_simp

end Junction

end TetrominoDeposition.Cell
