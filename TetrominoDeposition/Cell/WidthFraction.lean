/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {J W η ρ z₀ : ℝ}

lemma width_fraction (ho : RangeOrder H q R A)
    (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hs : rangeSlope v a b L h R w) (hh : 0 < h)
    (hW : 1 ≤ width v a L b h) (hx : 0 < X) (hl : X ≤ L)
    (he : a ≤ e) (he' : e ≤ A*h) :
    let W := width v a L b h
    let D := width v a X w e
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η*W ≤ D ∧ D ≤ R^6*(η*W) := by
  intro W D
  have ha := (abs_nonneg w).trans_lt hs.1
  have h₁ : 1 ≤ D := ((one_le_div ha).mpr he).trans (width_lower hv hf hs.1 hx (ha.trans_le he))
  have h₂ : 1 ≤ R^5 := one_le_pow₀ ho.period
  have h₃ := (lifted_mono hv hf hs.1 hx (ha.trans_le he) hl he').trans
    (lifted_up hv hf hs.1 (hx.trans_le hl) hh ho.big)
  have h₄ : lifted v a w L h ≤ R^5*W :=
    max_le (one_le_mul_of_one_le_of_one_le h₂ hW) hs.2.2
  have h₅ : D ≤ R^6*W := by
    refine ((le_max_right 1 D).trans h₃).trans ?_
    refine (mul_le_mul ho.base_le h₄ (zero_le_one.trans (lifted_one _ _ _ _ _))
      (zero_le_one.trans ho.period)).trans_eq ?_
    ring
  rcases le_total W D with h|h
  · exact ⟨1,zero_lt_one,le_rfl,by simpa using h,by simpa using h₅⟩
  have hw₀ := zero_lt_one.trans_le hW
  refine ⟨D/W,div_pos (zero_lt_one.trans_le h₁) hw₀,(div_le_one hw₀).mpr h,?_⟩
  rw [div_mul_cancel₀ _ hw₀.ne']
  exact ⟨le_rfl,le_mul_of_one_le_left (zero_le_one.trans h₁) (one_le_pow₀ ho.period)⟩

end Chord

end TetrominoDeposition.Cell
