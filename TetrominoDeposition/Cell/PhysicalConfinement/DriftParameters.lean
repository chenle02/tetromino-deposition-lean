/-
Le Chen. Choose the clip, strip width and exponential parameter before the space. Book,
Chapter 16 (E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Interface

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

variable {c L A C K ζ : ℝ}

lemma strip_parameters (hc : 0 < c) (hA : 0 < A) (L : ℝ) :
    ∃ K ζ : ℝ, 1 ≤ K ∧ 0 < ζ ∧ ζ < 1/8 ∧
      A * Real.sqrt (16*ζ) + L/K ≤ c/4 := by
  let K := max 1 (L/(c/8))
  let ζ := min (1/16) ((c/8/A)^2/16)
  have hk : 1 ≤ K := le_max_left _ _
  have hK := zero_lt_one.trans_le hk
  have hl : L/K ≤ c/8 :=
    (div_le_iff₀ hK).mpr ((div_le_iff₀' (by positivity : 0 < c/8)).mp (le_max_right _ _))
  have hs : 16*ζ ≤ (c/8/A)^2 := by
    linarith only [show ζ ≤ (c/8/A)^2/16 from min_le_right _ _]
  have hu : A * Real.sqrt (16*ζ) ≤ c/8 :=
    (le_div_iff₀' hA).mp ((Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (by positivity)))
  exact ⟨K,ζ,hk,by unfold ζ; positivity,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num),by linarith only [hu,hl]⟩

lemma strip_theta (hc : 0 < c) (hC : 0 < C) (hk : 1 ≤ K) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ*K ≤ 1 ∧ θ*(K^2+2*C) ≤ c/8 ∧ θ*c/8 < 1 := by
  have hK := zero_lt_one.trans_le hk
  let θ := min (min 1 (1/K)) (min ((c/8)/(K^2+2*C)) (1/c))
  obtain ⟨ha,hb⟩ := le_min_iff.mp (show θ ≤ _ from le_rfl)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hb
  exact ⟨θ,by unfold θ; positivity,h₁,(le_div_iff₀ hK).mp h₂,
    (le_div_iff₀ (by positivity)).mp h₃,by linarith only [(le_div_iff₀ hc).mp h₄]⟩

lemma wide_strip {B : ℝ → ℝ} (hB : Tendsto B atTop atTop) (hζ : 0 < ζ) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → 1 < ζ * B t ^ 2 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hB.eventually (eventually_gt_atTop (Real.sqrt (1/ζ))))
  refine ⟨T,fun t ht => (div_lt_iff₀' hζ).mp ?_⟩
  have he : Real.sqrt (1/ζ) < B t := hT t ht
  exact (Real.sqrt_lt (by positivity) (Real.sqrt_nonneg _ |>.trans he.le)).mp he

end TetrominoDeposition.Cell.PhysicalConfinement
