/-
Le Chen. Number of intervals and the two endpoint tests per interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.MeshDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {M d C : ℝ}

lemma MeshReady.count (hr : MeshReady S M d) (h : S.Physical v)
    (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4))) :
    1 ≤ meshCount S M d ∧ M^(cutExponent S d/4) ≤ (meshCount S M d:ℝ) ∧
      (meshCount S M d:ℝ) ≤ 2*M^(cutExponent S d/4) ∧ (meshCount S M d:ℝ) ≤ M := by
  have hM := zero_lt_one.trans_le hr.base
  have hc := (power_pos h hd).2.1
  have hp := Real.one_le_rpow hr.base (show 0 ≤ cutExponent S d/4 by positivity)
  have hl := Nat.le_ceil (M^(cutExponent S d/4))
  have hu : (meshCount S M d:ℝ) ≤ 2*M^(cutExponent S d/4) := by
    unfold meshCount
    linarith only [hp,Nat.ceil_lt_add_one (zero_le_one.trans hp)]
  have hs := hr.short
  rw [Real.rpow_sub hM,Real.rpow_one] at hs
  exact ⟨by exact_mod_cast hp.trans hl,hl,hu,hu.trans ((le_div_iff₀ (by positivity)).mp hs)⟩

lemma MeshReady.loss (hr : MeshReady S M d) (h : S.Physical v)
    (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4))) (hC : 1 ≤ C) :
    M^(-1:ℝ) + (meshCount S M d:ℝ)*(2*(C*M^(-cutExponent S d))) ≤
      (1+4*C)*M^(-meshExponent S d) := by
  have hM := zero_lt_one.trans_le hr.base
  have hc := (power_pos h hd).2.1
  have he := (mesh_pos h hd).2.trans (power_pos h hd).2.2.1.le
  have hu := (hr.count h hd).2.2.1
  have hp : meshExponent S d ≤ cutExponent S d/2 := min_le_left _ _
  have hC₀ := zero_lt_one.trans_le hC
  rw [add_mul,one_mul]
  refine add_le_add (Real.rpow_le_rpow_of_exponent_le hr.base (neg_le_neg he))
    ((mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_)
  calc
    _ = 4*C*M^(cutExponent S d/4 + -cutExponent S d) := by rw [Real.rpow_add hM]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr.base
      (by linarith only [hp,hc])) (by positivity)

end TetrominoDeposition.Shells.Diameter
