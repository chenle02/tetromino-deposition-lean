/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridProbability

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

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {X₀ K : ℝ}
  {sites gains : ℕ → ℤ} {rad err : ℕ → ℝ} {U₀ : ℕ → Set ℝ}

lemma whole_envelope (hf : RangeFrame H v a b T R A r q L D h) (hp : 1 ≤ p) :
    envelope H v a b (p*L) (p*(A*h))/(p*(A*h)) ≤ 40000000/A*r⁻¹ := by
  have ho := hf.ord
  have hv := ho.valid
  have hh := (tp_pos hf.time _).trans_le hf.height
  have ha := zero_lt_one.trans_le ho.big
  have hr := zero_lt_one.trans_le hf.level
  have hp' := zero_lt_one.trans_le hp
  have h₀ := one_le_mul_of_one_le_of_one_le hp hf.duration
  have h₁ : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have h₂ := envelope_drop hv hf.convex hf.even hf.slope h₀
    (by positivity : 0 < p*(A*h)) (inv_pos.mpr hp') h₁
    (inv_mul_cancel_left₀ hp'.ne' (A*h)).le
  rw [inv_mul_cancel_left₀ hp'.ne'] at h₂
  have h₃ : p⁻¹ ≤ (p⁻¹)^((1:ℝ)/2+H.δ+H.ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (inv_pos.mpr hp') h₁ hv.room
  have h₄ := (mul_le_mul_of_nonneg_right h₃
    (envelope_nonneg hv hf.slope (zero_lt_one.trans_le h₀) v _)).trans h₂
  have h₅ := (envelope_controlled hv hf.convex hf.even hf.slope hf.duration).growth h A hh ho.big
  have h₆ : A^H.ε ≤ 2 := by
    refine (Real.rpow_le_rpow ha.le ?_ hv.hε.le).trans ho.width
    exact ho.base_le.trans (by simpa only [pow_one] using
      (pow_le_pow_right₀ ho.period (by decide : (1:ℕ) ≤ 6)))
  have h₇ := h₅.trans (mul_le_mul_of_nonneg_right h₆
    (envelope_nonneg hv hf.slope (zero_lt_one.trans_le hf.duration) v _))
  have hi := h₄.trans h₇
  have hu : envelope H v a b L h = h/r :=
    (eq_div_iff hr.ne').mpr ((mul_comm _ _).trans hf.equation.symm)
  rw [hu,inv_mul_le_iff₀ hp'] at hi
  rw [div_le_iff₀ (by positivity)]
  exact hi.trans (by field_simp; linarith)

end Chord

end TetrominoDeposition.Cell
