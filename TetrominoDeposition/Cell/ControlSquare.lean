/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.ReadControl

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

variable {F G : Profile ℝ → ℝ} {T : ℝ}

lemma LocalTest.domination (hg : LocalTest A G) (h : MarkedClocks α P N B) (u T : ℝ) :
    ∃ D : Ω → ℝ, Integrable D P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, let y := G (scoreProfile N B u t ω)
        |y| ≤ D ω ∧ y^2 ≤ D ω := by
  obtain ⟨C,c,hC,hc,hb⟩ := hg.bound
  let D := readControl N B A u T (C^2) (2*c)
  refine ⟨fun ω => 1 + D ω,(integrable_const _).add (control_int h _ _ _ _ _),?_⟩
  filter_upwards [profile_nonneg h,profile_increases h] with ω hp hm
  intro t ht
  obtain ⟨i,hi,hg'⟩ := hb _ (hp u t)
  have hs : G (scoreProfile N B u t ω) ^ 2 ≤ D ω := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hg' 2
    rw [sq_abs,mul_pow,← Real.exp_natCast_mul] at he
    norm_num only [Nat.cast_ofNat] at he
    rw [← mul_assoc] at he
    exact he.trans (control_le A (sq_nonneg _) (by positivity) (hm u ht) hi)
  dsimp only
  constructor
  · nlinarith [sq_abs (G (scoreProfile N B u t ω)),
      sq_nonneg (|G (scoreProfile N B u t ω)|-1)]
  · linarith

lemma LocalTest.integrable (hg : LocalTest A G) (h : MarkedClocks α P N B) (u t : ℝ) :
    Integrable (G ∘ scoreProfile N B u t) P := by
  obtain ⟨D,hi,hb⟩ := hg.domination h u t
  apply hi.mono' (hg.measurable.comp_aemeasurable (profile_ae h u t)).aestronglyMeasurable
  filter_upwards [hb] with ω he
  rw [Real.norm_eq_abs]
  exact (he t le_rfl).1

end TetrominoDeposition.Cell
