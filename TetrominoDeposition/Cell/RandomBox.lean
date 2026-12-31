/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.JoinSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

lemma random_box_exp {F : Ω → Profile ℝ} {X : Ω → ℝ} {m c L : ℝ} {R : Ω → ℕ}
    (hθ : 0 ≤ θ) (hc : 0 ≤ c)
    (hi : ∀ j, Integrable (fun ω => Real.exp (θ * (F ω j - m))) P)
    (hb : ∀ j, (∫ ω, Real.exp (θ * (F ω j - m)) ∂P) ≤ c)
    (mr : Measurable R) (hir : Integrable (fun ω => (R ω:ℝ)) P)
    (hr : (∫ ω, (R ω:ℝ) ∂P) ≤ L) (hind : IndepFun R F P)
    (hx : Integrable (fun ω => Real.exp (θ * (X ω-m))) P)
    (he : ∀ᵐ ω ∂P, ∃ j ∈ joinSites z (R ω), X ω ≤ F ω j) :
    (∫ ω, Real.exp (θ * (X ω-m)) ∂P) ≤ (2*L+1)*c := by
  let C i := (2*(i:ℕ)+1:ℝ)*c
  have hC : Integrable (C ∘ R) P :=
    ((hir.const_mul (2:ℝ)).add (integrable_const 1)).mul_const _
  have hg := boxSum_mean hi hb z
  refine (random_index_sum (Y:=fun i => boxSum z θ m i ∘ F)
    hx (fun _ => (Real.exp_pos _).le) mr
    (fun i => hind.comp measurable_id (boxSum_meas z θ m i))
    (fun i => (hg i).1) (fun i ω => boxSum_nonneg _ _ _ _ _) hC
    (fun i => by unfold C; positivity) (fun i => (hg i).2)
    (he.mono fun ω hw => boxSum_bound hw hθ)).trans ?_
  unfold C
  rw [integral_mul_const,integral_add (hir.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  gcongr

end TetrominoDeposition.Cell
