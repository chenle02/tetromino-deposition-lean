/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.BlockDeviation
public import TetrominoDeposition.Cell.FloorBlock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T : Time}

lemma early_time (c A t : ℝ) (hc : 0 < c) (ht : t ≤ A) :
    1 ≤ Real.exp (c*A) * Real.exp (-c*t) := by
  rw [← Real.exp_add,Real.one_le_exp_iff]
  linarith [mul_le_mul_of_nonneg_left ht hc.le]

omit [IsProbabilityMeasure μ] in
lemma tail_from_multiples (h : Inputs μ P N B) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : b < a) (hT : 0 < T) (hd : 0 < d)
    (he : ∀ (m : ℕ) (z : ℤ),
      P.real {ω | scoreFromZero N B side u z (m*T) ω ≤ (m : ℝ)*(a*T)} ≤
        Real.exp (-d*m)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z (t : Time), 1 ≤ t →
      P.real {ω | scoreFromZero N B side u z t ω / (t : ℝ) < b} ≤
        C * Real.exp (-c * (t : ℝ)) := by
  let A := a * (T : ℝ) / (a-b)
  let c := d / (T : ℝ)
  have hc : 0 < c := div_pos hd hT
  refine ⟨max (Real.exp d) (Real.exp (c*A)),c,(Real.exp_pos _).trans_le (le_max_left _ _),
    hc,?_⟩
  intro z t ht
  have hp : (0 : ℝ) < t := show (0:Time) < t from zero_lt_one.trans_le ht
  rcases le_total A (t : ℝ) with hA|hA
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    refine le_trans ?_ ((he (wholeBlocks t T) z).trans (floor_decay t hT hd.le))
    apply real_event_le
    filter_upwards [fromZero_mono h side u z] with ω hω
    exact fun e => (hω (floor_fits t hT)).trans
      (((div_lt_iff₀ hp).mp e).le.trans (floor_threshold hT ha hb hA))
  · exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ |>.trans ((early_time c A t hc hA).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

theorem lower_deviation (h : Inputs μ P N B) (side : EndFixed) (u : ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z (t : Time), 1 ≤ t →
      P.real {ω | scoreFromZero N B side u z t ω / (t : ℝ) < lineSpeed P N B side u - ε} ≤
        C * Real.exp (-c * (t : ℝ)) := by
  let v := lineSpeed P N B side u
  have hv : 0 < v := zero_lt_one.trans_le (speed_bounds h side u).1
  obtain ⟨a,ha,hav⟩ := exists_between (max_lt hv (sub_lt_self v hε))
  obtain ⟨T,hT,d,hd,he⟩ := multiple_tail h hav
  exact tail_from_multiples h (le_max_left _ _ |>.trans ha.le)
    ((le_max_right _ _).trans_lt ha) hT hd he

end TetrominoDeposition.Cell
