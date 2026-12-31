/- Le Chen. P:sh-chord B4. The two candidate heights under a common fresh record. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.StepMean

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical Cell

namespace Step

variable {μ : Measure Mark} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks} {s r M v ε : ℝ}
    {χ : Catalogue → ℤ × ℤ}

def distance (χ : Catalogue → ℤ × ℤ) (a t : Time) (M : ℝ) (i j : ℤ) (x : ℝ)
    (p : Catalogue × Catalogue) : ℝ :=
  |x + (candidate χ a t j p - candidate χ a t i p) / M|

lemma distance_meas (hχ : Measurable χ) (a t : Time) (M : ℝ) (i j : ℤ) (x : ℝ) :
    Measurable (distance χ a t M i j x) :=
  continuous_abs.measurable.comp
    ((((candidate_meas hχ a t j).sub (candidate_meas hχ a t i)).div_const M).const_add x)

lemma distance_int {A B : Ω → ℝ} (hA : Integrable A P) (hB : Integrable B P) (M x : ℝ) :
    Integrable (fun ω => |x + (B ω - A ω) / M|) P :=
  ((integrable_const x).add ((hB.sub hA).div_const M)).abs

lemma distance_section (hc : Inputs μ P N B) (χ : Catalogue → ℤ × ℤ) (s r M : ℝ)
    (i j : ℤ) (x : ℝ) (ω : Ω) :
    (∫ ξ, distance χ (chordTime μ s) (chordTime μ r) M i j x
      (atCut (chordTime μ s) (recordOf N B ξ),recordOf N B ω) ∂P) =
      diff μ P N B M s (i + offset μ N B χ r i ω) (j + offset μ N B χ r j ω)
        (x + (prize μ N B χ r j ω - prize μ N B χ r i ω)/M) := by
  unfold diff
  refine integral_congr_ae ?_
  filter_upwards [search_event hc.1] with ξ hξ
  simp only [distance,candidate,recordOf,Trial.flat_past hξ.1 hξ.2]
  change |x + (chordScore μ N B s 0 (j + offset μ N B χ r j ω) ξ +
    prize μ N B χ r j ω - (chordScore μ N B s 0 (i + offset μ N B χ r i ω) ξ +
      prize μ N B χ r i ω)) / M| = _
  congr 1
  ring

/-- The next state uses the *same* fresh record for both choices. -/
lemma lower (hc : Inputs μ P N B) (hw : NearAt μ P N B v M r ε χ)
    (i j : ℤ) (x : ℝ) (Z : Ω → ℝ) (hi : Integrable Z P)
    (hz : ∀ᵐ ω ∂P, Z ω ≤ diff μ P N B M s (i + offset μ N B χ r i ω)
      (j + offset μ N B χ r j ω) (x + (prize μ N B χ r j ω - prize μ N B χ r i ω)/M))
    (h₁ : Integrable (value μ N B χ s r i) P) (h₂ : Integrable (value μ N B χ s r j) P) :
    (∫ ω, Z ω ∂P) ≤ ∫ ω, |x + (value μ N B χ s r j ω - value μ N B χ s r i ω)/M| ∂P := by
  let a := chordTime μ s
  let t := chordTime μ r
  let f := distance χ a t M i j x ∘ Prod.map (atCut a ∘ recordOf N B) (recordOf N B)
  have hl := (Trial.law hc a).comp (distance_meas hw.1 a t M i j x)
  have hf : Integrable f (P.prod P) := hl.integrable_iff.mp (distance_int h₁ h₂ M x)
  refine le_trans (b := ∫ p, f p ∂P.prod P) ?_ hl.integral_eq.symm.le
  rw [integral_prod_symm _ hf]
  exact integral_mono_ae hi hf.integral_prod_right
    (hz.mono fun ω hω => hω.trans_eq (distance_section hc χ s r M i j x ω).symm)

lemma point {a b c d : ℝ} (hM : 0 < M) (x : ℝ) (hc : c ≤ a) (hd : d ≤ b) :
    |x + (d-c)/M| ≤ |x + (b-a)/M| + ((a-c)+(b-d))/M := by
  have he : x + (d-c)/M = x + (b-a)/M + ((a-c)-(b-d))/M := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div,abs_of_pos hM]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hM.le

lemma upper {A B U V : Ω → ℝ} (hM : 0 < M) (x : ℝ)
    (hA : Integrable A P) (hB : Integrable B P) (hU : Integrable U P) (hV : Integrable V P)
    (hu : U ≤ᵐ[P] A) (hv : V ≤ᵐ[P] B) :
    (∫ ω, |x + (V ω-U ω)/M| ∂P) ≤ (∫ ω, |x + (B ω-A ω)/M| ∂P) +
      (((∫ ω, A ω ∂P)-(∫ ω, U ω ∂P))+((∫ ω, B ω ∂P)-(∫ ω, V ω ∂P)))/M := by
  have h₁ : Integrable (fun ω => A ω - U ω) P := hA.sub hU
  have h₂ : Integrable (fun ω => B ω - V ω) P := hB.sub hV
  have h₃ : Integrable (fun ω => ((A ω - U ω)+(B ω - V ω))/M) P :=
    (h₁.add h₂).div_const M
  rw [← integral_sub hA hU,← integral_sub hB hV,← integral_add h₁ h₂,← integral_div,
    ← integral_add (distance_int hA hB M x) h₃]
  refine integral_mono_ae (distance_int hU hV M x) ((distance_int hA hB M x).add h₃) ?_
  filter_upwards [hu,hv] with ω hω hω'
  exact point hM x hω hω'

end Step
end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
