/-
Le Chen. Exclude a failed median test on one film law. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripIterationLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripIteration

theorem film (unit : StripChoices) :
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks α ρ frames flags →
      let v := velocity ρ frames (marks ∘ flags)
      ∀ a c : ℝ, 0 < a → 0 < c → leftRate v a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
        ∀ᶠ H : ℕ in atTop,
          let A := base H
          let q := momentOrder H
          ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ usable ρ frames flags h a q →
            ∀ u : ℝ, |u| < a → heightScale h v a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
              let F := recordScore T u ∘ tape
              let B := envelope h v a u T
              ∀ m : ℝ, isMedian ρ F m → ∀ x : ℝ, 0 < x →
                x*(ρ.real {f | x < |F f-m|})^(1/q)/B x ≤ A⁻¹ := by
  intro α hα ρ _ hc v a c ha hc' hx hy
  obtain ⟨D,C,hd,hC,use⟩ := recursion unit α hα ρ hc a c ha hc' hx hy
  filter_upwards [use, small hd hC, eventually_gt_atTop 0] with H h hsmall hH
  intro A q
  have hq : 0 < q := by unfold q momentOrder; positivity
  filter_upwards [h] with X hX
  intro T hT K ζ hk hz hζ p hu u hw hs F B m hm x hpos
  by_contra! hf
  obtain ⟨E,Y,hY,h₀,he,hd'⟩ :=
    hX T hT K ζ hk hz hζ hu u hw hs m hm ⟨x,hpos,hf⟩ hq
  have hupp := iterate H E D C Y (zero_le_one.trans hC) hY.le he hd'
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  apply (lt_irrefl Y)
  calc
    Y ≤ 200*q^2*A^4*E 0 := h₀
    _ ≤ 200*q^2*A^4*((C*A^(-(10:ℝ))+4*D*A^(-(96:ℝ)))*Y) := by gcongr
    _ < Y := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left hY hsmall

end StripIteration

end TetrominoDeposition.Cell
