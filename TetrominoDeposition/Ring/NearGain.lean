/-
Le Chen. Each tested rank contributes an explicit reciprocal term. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.ProjectionTests
public import TetrominoDeposition.Ring.TailSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

lemma gain_total (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (j i : ℕ) :
    Integrable (fun ω => massHeight (deletedGain Z (j+1+i) j ω)) P ∧
    1 ≤ ∫ ω, massHeight (deletedGain Z (j+1+i) j ω) ∂P := by
  constructor
  · exact integrable_finsetSum _ (f := fun x ω => deletedGain Z (j+1+i) j ω x)
      fun x _ => (gain_columns ha h _ _ x).integrable one_le_two
  refine (increment_bounds ha h (j+i)).1.trans_eq ?_
  rw [increment_difference h (h.eraseRank j)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  rw [show j+i+1 = j+1+i by omega]
  simp only [deletedGain,show j+1+i-1 = j+i by omega,massHeight,Pi.sub_apply,
    Finset.sum_sub_distrib,comp_apply]

lemma near_response (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (j i : ℕ)
    (hL : 2048 ≤ L) (hi : i < (L^2+4095)/4096) :
    1/2 ≤ dotMean P (deletedGain Z (j+1+i) j) (tested Z j (probe (neighborhood L i))) := by
  let c := 1 - (neighborhood L i).card / (L:ℝ)
  have hc : 3/4 ≤ c := by
    have hb := (radius_card L i).trans (radiusBound_le_quarter hL hi)
    have hu : (neighborhood L i).card / (L:ℝ) ≤ 1/4 :=
      (div_le_iff₀ (by positivity : (0:ℝ) < L)).mpr (by linarith)
    dsimp [c]
    linarith
  obtain ⟨im,bm⟩ := gain_total ha h j i
  obtain ⟨it,bt⟩ := tail_mean ha h j i
  have ht := test_l2 h j (probe (neighborhood L i))
  refine le_trans ?_ (integral_mono_ae ((im.const_mul c).sub' it)
    (integrable_dot (gain_columns ha h (j+1+i) j) ht) ?_)
  · rw [integral_sub (im.const_mul c) it,integral_const_mul]
    have hb := mul_le_mul hc bm (by norm_num : (0:ℝ) ≤ 1)
      ((by norm_num : (0:ℝ) ≤ 3/4).trans hc)
    linarith
  filter_upwards [h.fits_ae ha,(h.later (j+1)).fits_ae ha] with ω hw hf
  have hz := hw (j+1)
  rw [List.range_succ,List.map_append,List.map_singleton] at hz
  simpa only [c,deletedGain,show j+1+i-1 = j+i by omega,tested] using
    gain_test (Z ω) j i (hf i) (fits_snoc hz).2

lemma near_contribution (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (n i : ℕ) (hin : i < n) (hL : 2048 ≤ L) (hi : i < (L^2+4095)/4096) :
    1 / (4 * radiusBound L i) ≤ contribution P Z n (n-1-i)
      (scaledTest (1/(2 * radiusBound L i)) (probe (neighborhood L i))) := by
  let φ := probe (neighborhood L i)
  have hc : CenteredTest φ := ⟨sum_probe_x _,sum_probe_a _⟩
  have hs (a) : ∑ x, φ a x ^ 2 ≤ radiusBound L i :=
    (sum_probe_sq _ a).trans (radius_card L i)
  have hb := near_response ha h (n-1-i) i hL hi
  rw [show n-1-i+1+i = n by omega] at hb
  have hp := radius_positive L i
  refine le_trans ?_ (contribution_bound ha h n (n-1-i) hc hs hb
    (show (0:ℝ) ≤ 1/(2 * radiusBound L i) by positivity))
  exact le_of_eq (by field_simp; ring)

end TetrominoDeposition.Ring
