/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ParentEstimate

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma masked_energy {V : Ω → ℝ} (hv : MemLp V 2 P)
    (hb : ∀ ω, |V ω| ≤ 2*B) {E : Set Ω} (he : NullMeasurableSet E P) :
    MemLp (E.indicator V) 2 P ∧
    (∫ ω, E.indicator V ω^2 ∂P) ≤ P.real E*(2*B)^2 := by
  have h : (fun ω => E.indicator V ω^2) = E.indicator (fun ω => V ω^2) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [hω]
  have hi := hv.integrable_sq.indicator₀ he
  constructor
  · apply (memLp_two_iff_integrable_sq (hv.aemeasurable.indicator₀ he).aestronglyMeasurable).mpr
    rwa [h]
  rw [h,integral_indicator₀ he]
  have ht : (∫ ω in E, V ω^2 ∂P) ≤ ∫ _ω in E, (2*B)^2 ∂P :=
    integral_mono hv.integrable_sq.integrableOn (integrable_const _) (fun ω =>
      sq_le_sq.mpr ((hb ω).trans (le_abs_self _)))
  simpa only [setIntegral_const,smul_eq_mul] using ht

omit [IsProbabilityMeasure P] in
lemma masked_pair {V X I : Ω → ℝ} (hv : MemLp V 2 P) (hx : MemLp X 2 P)
    (hi : ∀ ω, I ω = 0 ∨ I ω = 1)
    (he : MemLp ({ω | X ω ≠ 0 ∧ I ω = 0}.indicator V) 2 P) :
    pairing P X V-pairing P X (I*V) =
      pairing P X ({ω | X ω ≠ 0 ∧ I ω = 0}.indicator V) := by
  rw [sub_eq_iff_eq_add',← sub_eq_iff_eq_add,← pairing_sub_right hx hv he]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    rcases hi ω with h|h <;> by_cases hz : X ω = 0 <;> simp [h,hz]

end Chord

end TetrominoDeposition.Cell
