/-
Le Chen. Cost of summing each integer change of the strip record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Interface
public import TetrominoDeposition.Cell.PhysicalConfinement.Cutoff
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

lemma two_tails {a : ℝ} (ha : Real.exp (-a) < 1) :
    HasSum (fun i : ℤ => Real.exp (-a * |(i:ℝ)|))
      ((1 - Real.exp (-a))⁻¹ + Real.exp (-a) * (1 - Real.exp (-a))⁻¹) := by
  have h := hasSum_geometric_of_lt_one (Real.exp_pos _).le ha
  apply HasSum.of_nat_of_neg_add_one
  · convert h using 1
    funext n
    simp only [Int.cast_natCast, Nat.abs_cast, mul_comm (-a), Real.exp_natCast_mul]
  · convert h.mul_left (Real.exp (-a)) using 1
    funext n
    rw [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      abs_of_nonneg (by positivity), ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring

/-- Keep a positive real representative of the rate for taking logarithms. -/
lemma choose_change {θ δ ζ : ℝ} (ht : 0 < θ) (hd : 0 < δ) (hd' : δ < 1) (hz : 0 < ζ) :
    ∃ l r : ℝ, 0 < l ∧ 0 < r ∧ r < 1 ∧ rate θ δ l ζ = ENNReal.ofReal r := by
  obtain ⟨l,hl,he⟩ := PhysicalConfinement.small_tail (C := 1) (c := θ*ζ/3)
    (ε := δ/8) (by positivity) (by positivity)
  rw [one_mul, show (θ*ζ/3)*l = θ*l*ζ/3 by ring] at he
  let x := Real.exp (-(θ*l*ζ/3))
  have hx : 0 < x := Real.exp_pos _
  have hx' : x < 1 := he.trans_lt (by linarith)
  have hd₀ : 0 < 1-δ/2 := by linarith
  have hgap : 0 < 1-x := sub_pos.mpr hx'
  have hsum := two_tails hx'
  refine ⟨l, (1-δ/2)*((1-x)⁻¹+x*(1-x)⁻¹), by linarith, by positivity, ?_, ?_⟩
  · rw [← one_add_mul, ← mul_assoc, ← div_eq_mul_inv, div_lt_one hgap]
    change x ≤ δ/8 at he
    nlinarith only [hd,he,mul_pos hd hx]
  · unfold rate penalty
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_mul hd₀.le]

end TetrominoDeposition.Cell.PhysicalStrictDrop
