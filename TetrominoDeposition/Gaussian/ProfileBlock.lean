/-
Le Chen. Telescoping the actual profile and charging the squares error once. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.ProfileStep
public import TetrominoDeposition.Gaussian.CommonBend

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {n l m : ℕ} {I : Finset ℤ}
  {τ C K Q B : ℝ} {D : ℝ≥0}

lemma profile_block (hp : ProfileInput μ) (hw : WaveBound μ C)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hh : 0 < (l:ℝ)/n)
    (ht : 0 < τ) (htu : τ ≤ 1) (hr : Real.sqrt ((m:ℝ)*(l/(n:ℝ))) ≤ τ^3)
    (hI : I.Nonempty) (f : ℤ → ℝ) (c : ℝ)
    (hb : ∀ j < m, AnchorBound μ n l ((j*l:ℕ):ℤ) I hI B)
    (hk : 2*B/(l/(n:ℝ)) ≤ K*((l/(n:ℝ))*τ))
    (hi : Integrable (squareError D l m 0) μ)
    (he : (∫ X, squareError D l m 0 X ∂μ) ≤ Q * τ^4) :
    let r := (m:ℝ) * (l/(n:ℝ))
    let F := blockOffer n τ I f c
    MeanBudget μ (fun X => F X (X ((m*l:ℕ):ℤ)) - (F X 0 +
        bend τ (leftMass n τ I f X) c * (r * D) / 2))
      ((K + 3*(1+C+C) + (1+Q)) * (r * τ)) := by
  let r := (m:ℝ) * (l/(n:ℝ))
  have hs := budget_sum (m := m) (F := profileTerm n l τ I f c)
    (fun j hj => profile_step hp hw hj hl hh rfl ht htu hr hI f c (hb j hj) hk)
  have hq := common_bend ht (show 0 ≤ r from mul_nonneg (by positivity) hh.le)
    (leftMass n τ I f) (leftMass_pos hI f) c hi he
  refine (hs.add hq).congr ?_ (by unfold r; exact le_of_eq (by ring))
  filter_upwards [hp.1] with X hX
  dsimp only [profileTerm]
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub
    (fun j : ℕ => blockOffer n τ I f c X (X ((j*l:ℕ):ℤ))),quadratic_sum n hl hm,
    Nat.zero_mul,Nat.cast_zero,hX]
  unfold r
  ring

end TetrominoDeposition.Gaussian
