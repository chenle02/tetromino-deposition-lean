module

public import TetrominoDeposition.Cell.FlatTarget
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℕ} {a : ℝ}

/-- A factorial tail measured at multiples of four. -/
def FourTail (P : Measure Ω) (X : Ω → ℕ) (a : ℝ) :=
  ∀ k : ℕ, P.real {ω | 4*k ≤ X ω} ≤ a ^ k / k.factorial

def slice (X : Ω → ℕ) (k : ℕ) := {ω | X ω / 4 = k}

omit [MeasurableSpace Ω] in
lemma slices_cover (X : Ω → ℕ) : ⋃ k, slice X k = univ :=
  eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨X ω / 4, rfl⟩

omit [MeasurableSpace Ω] in
lemma slice_bound (p k : ℕ) {ω : Ω} (h : ω ∈ slice X k) :
    ‖(X ω : ℝ) ^ p‖ ≤ (4 : ℝ)^p * (2^p)^k := by
  change X ω / 4 = k at h
  have h₂ : k < 2^k := Nat.lt_two_pow_self
  have hm : X ω ≤ 4 * 2^k := by omega
  have hm' : (X ω : ℝ) ≤ 4 * 2^k := by exact_mod_cast hm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (X ω : ℝ)^p)]
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hm' p
  rw [mul_pow, ← pow_mul, mul_comm k p, pow_mul] at hp
  exact hp

lemma FourTail.slice_integral (h : FourTail P X a) (p k : ℕ) :
    (∫ ω in slice X k, ‖(X ω : ℝ) ^ p‖ ∂P) ≤
      (4 : ℝ)^p * ((2^p * a)^k / k.factorial) := by
  let M := (4:ℝ)^p * (2^p)^k
  have ht : P.real (slice X k) ≤ a^k / k.factorial := by
    refine le_trans (measureReal_mono ?_) (h k)
    intro ω hω
    change X ω / 4 = k at hω
    change 4*k ≤ X ω
    omega
  have he := norm_setIntegral_le_of_norm_le_const (μ := P)
    (s := slice X k) (f := fun ω => ‖(X ω : ℝ)^p‖) (C := M) (measure_lt_top _ _)
    (fun ω hω => by rw [norm_norm]; exact slice_bound p k hω)
  refine le_trans (le_trans (le_abs_self _) he) ?_
  refine (mul_le_mul_of_nonneg_left ht (by unfold M; positivity)).trans_eq ?_
  unfold M
  rw [mul_pow (2^p:ℝ)]
  ring

end TetrominoDeposition.Cell
