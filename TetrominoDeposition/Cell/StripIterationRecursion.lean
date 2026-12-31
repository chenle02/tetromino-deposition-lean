/-
Le Chen. Reduce a failed median test to scalar inequalities. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripIterationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripIteration

lemma lower {S z q A π V : ℝ} (hs : 0 < S) (ha : 0 < A) (hq : 0 < q)
    (hp : 0 < π) (hz : S/(10*A^2) ≤ z) (hv : π*z^2/(2*q^2) ≤ V) :
    π*S^2 ≤ 200*q^2*A^4*V := by
  have h₁ := (div_le_iff₀ (by positivity : 0 < 10*A^2)).mp hz
  have h₂ := (div_le_iff₀ (by positivity : 0 < 2*q^2)).mp hv
  calc
    π*S^2 ≤ π*(z*(10*A^2))^2 := by gcongr
    _ = 100*A^4*(π*z^2) := by ring
    _ ≤ 100*A^4*(V*(2*q^2)) := by gcongr
    _ = _ := by ring

-- Eliminate the child term for Z08 with one sequence and a positive common factor.
theorem recursion (unit : StripChoices) :
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks α ρ frames flags →
      let v := velocity ρ frames (marks ∘ flags)
      ∀ a c : ℝ, 0 < a → 0 < c → leftRate v a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
        ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
          let A := base H
          let q := momentOrder H
          let N := 100*H
          ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ usable ρ frames flags h a q →
            ∀ u : ℝ, |u| < a → heightScale h v a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
              let F := recordScore T u ∘ tape
              let B := envelope h v a u T
              ∀ m : ℝ, isMedian ρ F m →
                (∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(ρ.real {f | x < |F f-m|})^(1/q)/B x) →
                0 < q → ∃ (E : ℕ → ℝ) (Y : ℝ), 0 < Y ∧
                  Y ≤ 200*q^2*A^4*E 0 ∧ E N ≤ 4*D*A^4*Y ∧
                  ∀ d < N, 2*E d ≤ E (d+1)+C*A^(-(10:ℝ))*Y := by
  intro α hα ρ _ hc v a c ha hc' hx hy
  obtain ⟨D,C,hd,hC,use⟩ := unit α hα ρ hc a c ha hc' hx hy
  refine ⟨D,C,hd,hC,?_⟩
  filter_upwards [use] with H h
  intro A q N
  filter_upwards [h] with X hX
  intro T hT K ζ hk hz hζ p hu u hw hs F B m hm hf hq
  obtain ⟨b,z,r,_,hS,hπ,hl,hg,hv,he,hd'⟩ := hX T hT K ζ hk hz hζ hu u hw hs m hm hf
  let S := heightScale p v a u T r
  let π := r^(-q)
  let G := rampTail b m z q ∘ recordScore T u
  let j := fun d : ℕ => (2^H:ℕ)^(200+2000*d)
  let E := fun d => pieceEnergy ρ tape G (T / (j d : Time)) (j d)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨E,π*S^2,mul_pos hπ (pow_pos hS _),?_,?_,?_⟩
  · exact lower hS hA hq hπ hl.2.2.2.2.1 (hg.2.2.1.trans hv)
  · rw [← mul_assoc _ π]
    exact he
  · intro d hd''
    rw [← mul_assoc _ π]
    exact (hd' d hd'').1.trans (add_le_add le_rfl (hd' d hd'').2)

end StripIteration

end TetrominoDeposition.Cell
