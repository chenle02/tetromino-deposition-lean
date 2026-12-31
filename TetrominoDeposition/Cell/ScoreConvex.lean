/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.SpeedTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v ε : ℝ} {z : ℤ} {t : Time}

lemma lineScore_convex {n : Counts} (hn : good n) (hd : exactDepth n)
    (m : Marks) (z : ℤ) (w : Window) (side : EndFixed) :
    ConvexOn ℝ Set.univ (lineScore n m z w side) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨p,hp,he⟩ := (score_is_max (b:=m) (z:=z) (w:=w) (side:=side)
    (u:=a*u+b*v) hn hd).1
  have h₁ : pay side u p ≤ lineScore n m z w side u :=
    (score_is_max hn hd).2 (mem_image_of_mem _ hp)
  have h₂ : pay side v p ≤ lineScore n m z w side v :=
    (score_is_max hn hd).2 (mem_image_of_mem _ hp)
  rw [←he]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
  unfold pay
  linarith [congrArg (fun r : ℝ => r * (p.2:ℝ)) hab]

lemma mean_convex (h : Inputs μ P N B) (side : EndFixed) (z : ℤ) (t : Time) :
    ConvexOn ℝ Set.univ (fun u => ∫ ω, scoreFromZero N B side u z t ω ∂P) := by
  refine ⟨convex_univ,?_⟩
  intro u h₁ v h₂ a b ha hb hab
  simp only [smul_eq_mul]
  rw [← integral_const_mul,← integral_const_mul]
  have hi := (fromZero_int h side u z t).const_mul a
  have hj := (fromZero_int h side v z t).const_mul b
  rw [← integral_add hi hj]
  refine integral_mono_ae (fromZero_int h _ _ _ _) (hi.add hj) ?_
  filter_upwards [search_event h.1] with ω hw
  exact (lineScore_convex hw.1 hw.2 (B ω) z (initialWindow t) side).2 h₁ h₂ ha hb hab

end TetrominoDeposition.Cell
