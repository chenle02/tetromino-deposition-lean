/-
Le Chen. Integer prices and moments of flat spatial differences. Book, Chapters 13 and 15. For the
underlying price comparison, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.MeanRemainder
public import TetrominoDeposition.Cell.LatticePower
public import TetrominoDeposition.Cell.PowerWeights

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {y : ℤ} {t : Time} {B : Bits} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma expansion_mean (h : MarkedClocks α P N M) (t : Time) (y : ℤ)
    (hk : Even k) (h2 : 2 ≤ k) :
    HasSum (fun a : ℤ => curvature k a * (hinge P N M t y 0 a - max (-(a:ℝ)) 0))
      (flatMoment P N M t y k) := by
  let X := diffScore N M t y 0
  let F := fun a ω => curvature k a * remainderAt a (X ω)
  let f := fun ω => X ω^k+X ω
  have hi (a : ℤ) : Integrable (F a) P := (remainder_average h t y a).1.const_mul _
  have hs : ∀ᵐ ω ∂P, HasSum (fun a => F a ω) (f ω) := by
    filter_upwards [integer_diff h t y] with ω hw
    obtain ⟨x,hx⟩ := hw
    change X ω = _ at hx
    simp only [F,f,hx]
    exact lattice_power hk h2 x
  have hx := (diff_mean h t y 0).1
  have hl := diff_power h t y k
  have hf : Integrable f P := hl.add hx
  have hg : Integrable (fun ω => ∑' a, F a ω) P :=
    hf.congr (hs.mono fun _ hω => hω.tsum_eq.symm)
  have hw := hasSum_integral_of_dominated_convergence F
    (fun a => (hi a).aestronglyMeasurable)
    (fun a => Eventually.of_forall fun ω => le_of_eq (Real.norm_of_nonneg
      (mul_nonneg (curvature_nonneg hk a) (remainder_nonneg a (X ω)))))
    (hs.mono fun _ hω => hω.summable) hg hs
  have he : (∫ ω, f ω ∂P) = flatMoment P N M t y k := by
    unfold f
    rw [integral_add hl hx,(diff_mean h t y 0).2,add_zero]
    rfl
  rw [he] at hw
  refine hw.congr_fun fun a => ?_
  simp only [F,X,integral_const_mul,(remainder_average h t y a).2]

lemma price_expansion (h : MarkedClocks α P N M) (t : Time) (y : ℤ)
    (hk : Even k) (h2 : 2 ≤ k) :
    HasSum (fun a => curvature k a * tieCost P N M t y a)
      (flatMoment P N M t (y+1) k - flatMoment P N M t y k) := by
  refine ((expansion_mean h t (y+1) hk h2).sub (expansion_mean h t y hk h2)).congr_fun ?_
  intro a
  unfold tieCost
  ring

lemma tie_sum (h : MarkedClocks α P N M) (t : Time) (y : ℤ) :
    HasSum (tieCost P N M t y) ((flatMoment P N M t (y+1) 2 - flatMoment P N M t y 2)/2) := by
  refine ((price_expansion h t y even_two le_rfl).div_const 2).congr_fun fun a => ?_
  rw [show curvature 2 a = 2 by unfold curvature; ring]
  ring

end Competition

end TetrominoDeposition.Cell
