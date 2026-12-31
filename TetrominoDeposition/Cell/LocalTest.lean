/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.ReadLaunch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

/-- To justify differentiating an expectation it suffices to dominate
the integrand by an exponential at one of finitely many coordinates. -/
structure LocalTest (A : Finset ℤ) (G : Profile ℝ → ℝ) : Prop where
  measurable : Measurable G
  agrees : ∀ f g, EqOn f g (A : Set ℤ) → G f = G g
  bound : ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
    ∀ h : Profile ℝ, 0 ≤ h → ∃ i ∈ A, |G h| ≤ C * Real.exp (c * h i)

variable {F : Profile ℝ → ℝ}

lemma LocalRead.height (hf : LocalRead A F) (h : Profile ℝ) (hh : 0 ≤ h) :
    ∃ i ∈ A, |F h| ≤ |F 0| + h i := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image A h hf.nonempty
  let g := fun j => min (h j) (h i)
  have he : F h = F g := hf.agrees h g fun j hj => (min_eq_left (hm j hj)).symm
  have hb : F g ≤ F 0 + h i := by
    rw [← hf.add_const]
    exact hf.mono fun j => by simp [g]
  have hp : 0 ≤ h i := hh i
  refine ⟨i,hi,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [hf.mono hh,neg_le_abs (F 0)]
  · linarith [le_abs_self (F 0)]

lemma LocalRead.test (hf : LocalRead A F) : LocalTest A F := by
  refine ⟨hf.measurable,hf.agrees,Real.exp |F 0|,1,(Real.exp_pos _).le,zero_le_one,?_⟩
  intro h hh
  obtain ⟨i,hi,hb⟩ := hf.height h hh
  refine ⟨i,hi,hb.trans ?_⟩
  rw [one_mul,← Real.exp_add]
  linarith [Real.add_one_le_exp (|F 0| + h i)]

def expRead (θ : ℝ) (F : Profile ℝ → ℝ) (h : Profile ℝ) := Real.exp (θ * F h)

lemma LocalRead.test_exp (hf : LocalRead A F) (θ : ℝ) : LocalTest A (expRead θ F) := by
  refine ⟨(measurable_const.mul hf.measurable).exp,fun f g h => ?_,
    Real.exp (|θ| * |F 0|),|θ|,(Real.exp_pos _).le,abs_nonneg _,?_⟩
  · simp only [expRead,hf.agrees f g h]
  intro h hh
  obtain ⟨i,hi,hb⟩ := hf.height h hh
  refine ⟨i,hi,?_⟩
  rw [expRead,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp,← mul_add]
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

end TetrominoDeposition.Cell
