/-
Le Chen. A current moment bound uniform in site and in deterministic age. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSlopeTimeLaw
public import TetrominoDeposition.Ages.PrefixParameters
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap T t A : ℝ} (G : X.GapSetup ν cap)

lemma current_bound (hT : 1 ≤ T) (hA : 1 ≤ A) (ht : t ∈ Icc 0 (A*T)) (i : ℤ) :
    (∫ z, |X.current t i z| ∂ν.prod X.law) ≤
      G.D*(1+G.L*A)*X.envelope 0 (1/8) T := by
  refine ((G.current_law t i).comp continuous_abs.measurable).integral_eq.trans_le ?_
  rw [mul_assoc]
  have hp := zero_lt_one.trans_le hA
  have hL := G.hL
  have hB := G.B_pos hT
  have hh : X.envelope 0 (1/8) T ≤ (1+G.L*A)*X.envelope 0 (1/8) T :=
    le_mul_of_one_le_left hB.le (le_add_of_nonneg_right (by positivity))
  rcases lt_or_ge t 1 with h | h
  · exact ((G.stat.2 ν G.limit).1 t ⟨ht.1,h⟩).trans
      (le_mul_of_one_le_right G.hD.le ((G.B_one hT).trans hh))
  refine (((G.stat.2 ν G.limit).2 t h).2.1).trans (mul_le_mul_of_nonneg_left ?_ G.hD.le)
  rcases le_total t T with h' | h'
  · refine le_trans ?_ hh
    exact (one_le_div (G.B_pos h)).mp
      ((Real.one_le_rpow ((one_le_div (zero_lt_one.trans_le h)).mpr h')
        (by norm_num : (0:ℝ) ≤ 1/8)).trans (G.ratios t h T h').1)
  refine (flat_ratio_upper G.ratios G.hζ G.hL hB hT h').trans
    (mul_le_mul_of_nonneg_right ?_ hB.le)
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (zero_lt_one.trans_le hT)).mpr ht.2)
    G.hL.le).trans (le_add_of_nonneg_left zero_le_one)

lemma current_prob (hT : 1 ≤ T) (hA : 1 ≤ A) (ht : t ∈ Icc 0 (A*T)) (i : ℤ)
    {u : ℝ} (hu : 0 < u) :
    (ν.prod X.law).real
      {z | (G.D*(1+G.L*A)/u)*X.envelope 0 (1/8) T ≤ |X.current t i z|} ≤ u := by
  have hi : Integrable (fun z => |X.current t i z|) (ν.prod X.law) :=
    (((G.inv.2 t ht.1).2 i).1).abs
  have hp := zero_lt_one.trans_le hA
  have hL := G.hL
  have hD := G.hD
  have hB := G.B_pos hT
  let M := G.D*(1+G.L*A)/u
  have hm : 0 < M := by unfold M; positivity
  refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi _).trans
    ((G.current_bound hT hA ht i).trans_eq ?_)) (mul_pos hm hB)
  rw [mul_right_comm M,show M*u = G.D*(1+G.L*A) from div_mul_cancel₀ _ hu.ne']

end TetrominoDeposition.Ages.Diagram.GapSetup
