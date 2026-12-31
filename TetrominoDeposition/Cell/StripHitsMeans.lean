/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsEvents

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripHits

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def Means (P : Measure Ω) (f : Ω → ℝ) (b : ℝ) : Prop :=
  Integrable f P ∧ (∫ ω, f ω ∂P) = b

lemma Means.event {U : Set Ω} (hu : NullMeasurableSet U P) :
    Means P (tick U) (P.real U) := by
  refine ⟨(integrable_const _).indicator₀ hu, ?_⟩
  unfold tick
  rw [integral_indicator₀ hu, setIntegral_const, smul_eq_mul, mul_one]

omit [IsProbabilityMeasure P] in
lemma Means.sum (s : Finset ι) {f : ι → Ω → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Means P (f i) (b i)) :
    Means P (fun ω => ∑ i ∈ s, f i ω) (∑ i ∈ s, b i) := by
  have hi := fun i h' => (h i h').1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (Finset.sum_congr rfl fun i h' => (h i h').2)⟩

omit [IsProbabilityMeasure P] in
lemma Means.bound {f g : Ω → ℝ} {b c : ℝ} (hf : Means P f b) (hg : Means P g c)
    (h : ∀ᵐ ω ∂P, f ω ≤ g ω) : b ≤ c := by
  rw [← hf.2, ← hg.2]
  exact integral_mono_ae hf.1 hg.1 h

omit [IsProbabilityMeasure P] in
lemma Means.scale {f : Ω → ℝ} {b : ℝ} (hf : Means P f b) (r : ℝ) :
    Means P (fun ω => r * f ω) (r * b) :=
  ⟨hf.1.const_mul r, (integral_const_mul _ _).trans (congrArg (r * ·) hf.2)⟩

omit [IsProbabilityMeasure P] in
lemma Means.add {f g : Ω → ℝ} {b c : ℝ} (hf : Means P f b) (hg : Means P g c) :
    Means P (fun ω => f ω + g ω) (b+c) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

end StripHits

end TetrominoDeposition.Cell
