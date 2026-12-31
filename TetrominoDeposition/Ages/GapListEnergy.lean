/-
Le Chen. Energy at the first width and mean slope at a later hit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapList
public import TetrominoDeposition.Ages.GapJensen
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapSetup

variable (G : X.GapSetup ν cap)

lemma energy_at (ht : 1 ≤ t) (hn : X.width 0 (1/8) cap t ≤ (2:ℝ)^n)
    (hb : 0 < b) (hh : X.slope 0 (1/8) cap t ≤ 2*b) :
    gapEnergy ν b n ≤ 1+4*G.D := by
  have he := (((G.stat.2 ν G.limit).2 t ht).1 ((2:ℤ)^n))
  rw [Int.cast_pow,Int.cast_ofNat,abs_of_pos (by positivity)] at he
  have h₁ := (G.WH ht).symm.le.trans
    (mul_le_mul_of_nonneg_right hn (G.H_pos ht).le)
  have hd := G.hD
  refine (gap_energy_le G.limit G.inv b n).trans (add_le_add le_rfl ?_)
  unfold gapSlope
  simp_rw [abs_div, abs_of_pos (by positivity : 0 < b*2^n), integral_div]
  rw [div_le_iff₀ (by positivity)]
  exact he.trans (by
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add h₁ (le_refl _)) hd.le)
    linarith only [mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ G.D*2^n)])

lemma slope_mean (ht : 1 ≤ t) (hn : X.width 0 (1/8) cap t ≤ 2*(2:ℝ)^n) :
    (∫ P, |gapSlope (X.slope 0 (1/8) cap t) n P| ∂ν) ≤ 3*G.D := by
  have he := (((G.stat.2 ν G.limit).2 t ht).1 ((2:ℤ)^n))
  rw [Int.cast_pow,Int.cast_ofNat,abs_of_pos (by positivity)] at he
  have hh := G.H_pos ht
  have h₁ := (G.WH ht).symm.le.trans (mul_le_mul_of_nonneg_right hn hh.le)
  unfold gapSlope
  simp_rw [abs_div, abs_of_pos (by positivity : 0 < X.slope 0 (1/8) cap t*2^n), integral_div]
  rw [div_le_iff₀ (by positivity)]
  exact he.trans (by linarith only [mul_le_mul_of_nonneg_left h₁ G.hD.le])

end GapSetup

end Diagram

end TetrominoDeposition.Ages
