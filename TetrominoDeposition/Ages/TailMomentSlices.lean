/-
Le Chen. Integer levels for integrating an exponential tail. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreInput
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*}

def tailSlice (f : Ω → ℝ) (B : ℝ) (n : ℕ) : Set Ω :=
  {ω | ⌈f ω / B⌉₊ = n}

lemma tailSlice_univ (f : Ω → ℝ) (B : ℝ) : (⋃ n, tailSlice f B n) = univ :=
  eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨_, rfl⟩

lemma tailSlice_disjoint (f : Ω → ℝ) (B : ℝ) :
    Pairwise (Disjoint on tailSlice f B) := by
  intro n m h
  refine Set.disjoint_left.mpr fun ω hn hm => h ?_
  exact (show ⌈f ω / B⌉₊ = n from hn).symm.trans hm

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → ℝ} {B c C : ℝ}

omit [IsProbabilityMeasure P] in
lemma tailSlice_meas (hf : AEMeasurable f P) (B : ℝ) (n : ℕ) :
    NullMeasurableSet (tailSlice f B n) P := by
  have hm : AEMeasurable (fun ω => ⌈f ω / B⌉₊) P :=
    Nat.measurable_ceil.comp_aemeasurable (hf.div_const B)
  exact hm.nullMeasurableSet_preimage (measurableSet_singleton n)

/-- Above level one, a strict tail at half the level covers the slice.
The first two levels use the full probability bound. -/
lemma tailSlice_mass (hc : 0 < c) (hB : 0 < B)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*B < f ω} ≤ C * Real.exp (-c*z)) (n : ℕ) :
    P.real (tailSlice f B n) ≤ max C (Real.exp c) * Real.exp (-(c/2)*n) := by
  rcases le_or_gt 2 (n:ℝ) with hn | hn
  · have h := ht ((n:ℝ)/2) (by linarith only [hn])
    rw [show -c*((n:ℝ)/2) = -(c/2)*n by ring] at h
    refine (measureReal_mono ?_).trans (h.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    intro ω hω
    change ⌈f ω / B⌉₊ = n at hω
    have hp : 0 < f ω / B := by
      rw [← Nat.ceil_pos, hω]
      exact_mod_cast (show (0:ℝ) < n by linarith only [hn])
    have hu := Nat.ceil_lt_add_one hp.le
    rw [hω] at hu
    exact (lt_div_iff₀ hB).mp (by linarith only [hn, hu])
  · have he : 1 ≤ Real.exp c * Real.exp (-(c/2)*n) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith only [mul_lt_mul_of_pos_left hn hc]
    refine (measureReal_mono (subset_univ _)).trans ?_
    rw [probReal_univ]
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

omit [IsProbabilityMeasure P] in
lemma tailSlice_norm (hf : AEMeasurable f P) (hn : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hB : 0 < B) (k n : ℕ) :
    ∀ᵐ ω ∂P.restrict (tailSlice f B n), ‖f ω ^ k‖ ≤ ((n:ℝ)*B)^k := by
  filter_upwards [ae_restrict_mem₀ (tailSlice_meas hf B n), ae_restrict_of_ae hn] with ω hω hp
  change ⌈f ω / B⌉₊ = n at hω
  have hu : f ω ≤ (n:ℝ)*B := (div_le_iff₀ hB).mp (Nat.ceil_le.mp hω.le)
  rw [Real.norm_of_nonneg (pow_nonneg hp k)]
  exact pow_le_pow_left₀ hp hu k

end TetrominoDeposition.Ages.Diagram
