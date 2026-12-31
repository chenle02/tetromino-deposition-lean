/-
Le Chen. Rescale the central cutoff and take the small-slope limit. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureCompetitors
public import TetrominoDeposition.Endgame.CurvatureGatedLoss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

lemma loss_scale {A B d H J r : ℝ} (hb : 0 < B) (hd : 0 < d) (hh : 0 < H)
    (hr : 0 < r) (ha : r ≤ A*B^2) (hj : J^2 = 4*H*A^2*d) :
    4*(H/B)*r^2*d ≤ B*(J*B)^2 := by
  apply le_trans (b := 4*(H/B)*(A*B^2)^2*d)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ha 2) (by positivity)) hd.le
  rw [mul_pow J, hj]
  field_simp
  exact le_rfl

lemma exp_scale {A B d H J r : ℝ} (hb : 0 < B) (hd : 0 < d) (hh : 0 < H)
    (ha : r ≤ A*B^2) :
    1 / (2*Real.exp ((J+2*A*H)*H/d)*H^2) * B^3 ≤
      B / (2*Real.exp ((J*B + 2*r*(H/B))*(H/B)/d)*(H/B)^2) := by
  have he : (J*B + 2*r*(H/B))*(H/B)/d ≤ (J+2*A*H)*H/d := by
    apply div_le_div_of_nonneg_right _ hd.le
    apply le_trans (b := (J*B + 2*(A*B^2)*(H/B))*(H/B))
    · gcongr
    apply le_of_eq
    field_simp
  apply le_trans (b := B / (2*Real.exp ((J+2*A*H)*H/d)*(H/B)^2))
  · apply le_of_eq
    field_simp
  exact div_le_div_of_nonneg_left hb.le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr he) (by norm_num)) (sq_nonneg _))

lemma response_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : LocalData Ω} {α : unitInterval}
    {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}
    (hd : 0 < d) (hw : Gaussian.Walk ν d) (hc : MarkedClocks α P D.N D.A)
    (hs : Scales D) (ho : EndDirections P D) (hl : LocalBounds P D ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, c * D.B t ^ 3 ≤ D.response P ν t := by
  obtain ⟨A,H,hA,hh,he⟩ := competitors hw hc hs ho hl
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  let J := Real.sqrt (4*H*(A+1)^2*d)
  have hj : 0 < J := by unfold J; positivity
  have hj' : J^2 = 4*H*(A+1)^2*d := Real.sq_sqrt (by positivity)
  refine ⟨1/(2*Real.exp ((J+2*(A+1)*H)*H/d)*H^2),by positivity,?_⟩
  have hb := hs.choose_spec.2
  filter_upwards [he,hb] with t het hbt
  have hB := zero_lt_one.trans_le hbt.1
  let r := ⌈A * D.width t⌉₊
  have hr : A * D.B t^2 ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  have ha : (r:ℝ) ≤ (A+1)*D.B t^2 := by
    have hlt : (r:ℝ) < A * D.B t^2 + 1 := Nat.ceil_lt_add_one (show 0 ≤ A * D.B t^2 by positivity)
    linarith only [hlt, one_le_pow₀ hbt.1 (n := 2)]
  exact (exp_scale hB hp hh ha).trans (ramp_response hd hw hc hl hs
    (by exact_mod_cast hr') (div_pos hh hB) (mul_pos hj hB) hB (het r hr)
    (loss_scale hB hp hh hr' ha hj'))

end TetrominoDeposition.Endgame.Curvature
