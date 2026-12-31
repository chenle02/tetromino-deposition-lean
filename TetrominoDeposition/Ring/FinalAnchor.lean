/-
Le Chen. The last launch compared with the previous column on short rings. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.ProjectionTests
public import TetrominoDeposition.Ring.SmallProbe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

lemma last_response (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (j : ℕ) :
    1 ≤ dotMean P (deletedGain Z (j+1) j) (tested Z j smallProbe) := by
  have hc : (∫ _ : Ω, (1 : ℝ) ∂P) = 1 := by rw [integral_const,probReal_univ,one_smul]
  have hi := integrable_dot (gain_columns ha h (j+1) j) (test_l2 h j smallProbe)
  refine hc.ge.trans (integral_mono_ae (integrable_const _) hi ?_)
  filter_upwards [h.fits_ae ha] with ω hw
  have hw' := hw (j+1)
  rw [List.range_succ,List.map_append,List.map_singleton] at hw'
  have eq : deletedGain Z (j+1) j ω = launch (height (Z ω) j) (Z ω j) - height (Z ω) j := by
    unfold deletedGain
    have he := height_erase (Z ω) j 0
    rw [Nat.add_zero] at he
    rw [Nat.add_sub_cancel,height_insert (Z ω) j 0,he]
    rfl
  rw [eq]
  exact smallProbe_gain (a := Z ω j) (fits_snoc hw').2 ha.1 _

lemma small_count_lower (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (n : ℕ) (hn : 1 ≤ n) : 1/(2*(L:ℝ)) ≤ ∫ ω, widthSq (height (Z ω) n) ∂P := by
  have hc : CenteredTest (smallProbe (L := L)) := ⟨sum_small_x,sum_small_a⟩
  have hb := sum_contributions ha h hn (fun _ => scaledTest (1/2) smallProbe)
    (fun _ _ => hc.scale _)
  rw [Finset.sum_range_one, Nat.sub_zero] at hb
  have hv : 1 ≤ dotMean P (deletedGain Z n (n-1)) (tested Z (n-1) smallProbe) := by
    simpa only [Nat.sub_add_cancel hn] using last_response ha h (n-1)
  have he := (contribution_bound ha h n (n-1) hc sum_small_sq hv
    (show (0:ℝ) ≤ 1/2 by norm_num)).trans hb
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*L)]
  linarith only [he]

end TetrominoDeposition.Ring
