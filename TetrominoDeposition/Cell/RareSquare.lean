/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ThinRamps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma support_mass (hπ : 0 < π) (hq : 8 ≤ q) (hp : 0 ≤ p)
    (hu : p ≤ Real.exp 8 * π) : effectiveMass π q p ≤ Real.exp 8 * π := by
  unfold effectiveMass
  split
  next h =>
    have ht : 0 < q := by linarith
    have he : 0 ≤ 1-4/q := sub_nonneg.mpr ((div_le_one ht).mpr (by linarith))
    have hm := Real.rpow_le_one (div_nonneg hp hπ.le) ((div_le_one hπ).mpr h) he
    exact (mul_le_of_le_one_right hπ.le hm).trans
      (le_mul_of_one_le_left hπ.le (Real.one_le_exp_iff.mpr (by norm_num)))
  exact hu

omit [IsProbabilityMeasure P] in
lemma RareRamp.square (hs : RareRamp P G π q S) (hπ : 0 < π) (hq : 8 ≤ q)
    (hC : 12*Real.exp 8 ≤ C) :
    (∫ ω, G ω^2 ∂P) ≤ C*S^2*π := by
  have he : (∫ ω in rampActive G, G ω^2 ∂P) = ∫ ω, G ω^2 ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω hω => by
      simp [show G ω = 0 from not_ne_iff.mp hω])
  rw [← he]
  refine (hs.thin.bound _).trans ?_
  have hu := support_mass hπ hq measureReal_nonneg hs.support
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 12*S^2),
    mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ S^2*π)]

end Chord

end TetrominoDeposition.Cell
