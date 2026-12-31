/-
Le Chen. Splitting the launch times and bounding the two main costs. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsTarget
public import TetrominoDeposition.Cell.PairedContactsEndClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition

universe u

namespace PairedBound

variable {Ω : Type u} [MeasurableSpace Ω]

lemma split_time (μ : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (t : Time) (y : ℤ) (p : ℕ) {h : ℝ} (hh : 1 ≤ h) (P : ℝ) :
    contactCount μ N M t y p h =
      endContactCount μ N M t y p h P + lateContactCount μ N M t y p h P := by
  unfold endContactCount lateContactCount
  rw [contactCount_eq, ← tsum_add]
  refine tsum_congr fun a => ?_
  rw [← mul_add]
  rcases le_total (3*h^P) (t:ℝ) with ht | ht
  · rw [min_eq_right ht, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (by positivity) ht]
  · simp [min_eq_left ht, Ioc_eq_empty_of_le ht]

/-- Negative constants in the existential input bounds may be raised to one. -/
lemma increase {C D x T : ℝ} (hC : C ≤ D) (hD : 0 ≤ D) (hx : 0 ≤ x) (ht : 0 ≤ T) :
    ENNReal.ofReal (C*T * Real.exp (C*x)) ≤ ENNReal.ofReal (D*T * Real.exp (D*x)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_right hC ht)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hx))
    (Real.exp_nonneg _) (mul_nonneg hD ht))

/-- Choose one coefficient before the clock space, including the factor T
without dividing by it. The first summand bounds the end interval. -/
lemma costs {A B C E δ ε ξ γ : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hd : δ ≤ γ) (he : ε ≤ γ) (hx : ξ ≤ γ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x : ℝ, 1 ≤ x → ∀ T : ℝ, 0 ≤ T →
      ENNReal.ofReal (E*T * Real.exp (E*x^ξ)) +
        ENNReal.ofReal (A * Real.exp (A*x^δ)) *
          ENNReal.ofReal (C*T * Real.exp (C*(B*x)^ε)) ≤
        ENNReal.ofReal (L*T * Real.exp (L*x^γ)) := by
  let U := max E 1
  let V := max C 1
  have hu : 1 ≤ U := le_max_right _ _
  have hv : 1 ≤ V := le_max_right _ _
  let L := max (U + A*V) (A + V * B^ε)
  have h1 : U + A*V ≤ L := le_max_left _ _
  have h2 : A + V * B^ε ≤ L := le_max_right _ _
  have h3 : U ≤ L := le_trans (le_add_of_nonneg_right (by positivity)) h1
  refine ⟨L, hu.trans h3, fun x h T ht => ?_⟩
  refine (add_le_add (increase (show E ≤ U from le_max_left _ _) (by positivity)
    (by positivity) ht) (mul_le_mul_right (increase (show C ≤ V from le_max_left _ _)
      (by positivity) (by positivity) ht) _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have g₁ : U*x^ξ ≤ L*x^γ := mul_le_mul h3
    (Real.rpow_le_rpow_of_exponent_le h hx) (by positivity) (by positivity)
  have g₂ : A*x^δ + V*(B*x)^ε ≤ L*x^γ := by
    rw [Real.mul_rpow (by positivity : 0 ≤ B) (by positivity : 0 ≤ x), ← mul_assoc V]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hd)
      (by positivity)) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h he)
      (by positivity))
  calc
    _ = U*T * Real.exp (U*x^ξ) + A*V*T * Real.exp (A*x^δ + V*(B*x)^ε) := by
      rw [Real.exp_add]; ring
    _ ≤ U*T * Real.exp (L*x^γ) + A*V*T * Real.exp (L*x^γ) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr g₁) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr g₂) (by positivity))
    _ ≤ _ := by
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ht) (Real.exp_nonneg _)

end PairedBound

end TetrominoDeposition.Cell
