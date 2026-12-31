/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.PatternCases

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

variable {M : Ω → Marks} {a b : Time}

omit [IsProbabilityMeasure P] in
lemma split_integral {R : Ω → Catalogue} {Y : Ω → ℝ}
    (mr : Measurable R) (hi : Integrable Y P) (K : Finset ℤ) (a : Time) :
    (∫ ω, Y ω ∂P) =
      (∫ ω in R ⁻¹' multipleSet K a, Y ω ∂P) +
      (∫ ω in R ⁻¹' quietSet K a, Y ω ∂P) +
      ∑ p ∈ tags K, ∫ ω in R ⁻¹' singleSet K a p, Y ω ∂P := by
  let Z := fun (s : Set Catalogue) => (R ⁻¹' s).indicator Y
  have e : Y = fun ω => Z (multipleSet K a) ω + Z (quietSet K a) ω +
      ∑ p ∈ tags K, Z (singleSet K a p) ω := by
    funext ω
    have h (s : Set Catalogue) : Z s ω = s.indicator (fun _ => Y ω) (R ω) := by
      by_cases hx : R ω ∈ s <;> simp [Z,hx]
    simp only [h]
    exact pattern_cases _ _ _ _
  have hm := (multiple_meas K a).preimage mr
  have hq := (quiet_meas K a).preimage mr
  have hs (p : Tag) := (single_meas K a p).preimage mr
  have hm' : Integrable (fun ω => Z (multipleSet K a) ω + Z (quietSet K a) ω) P :=
    (hi.indicator hm).add (hi.indicator hq)
  have hs' (p : Tag) (_ : p ∈ tags K) : Integrable (Z (singleSet K a p)) P :=
    hi.indicator (hs p)
  conv_lhs => rw [e]
  rw [integral_add hm' (integrable_finsetSum _ hs'),
    integral_finsetSum _ hs']
  unfold Z
  rw [integral_add (hi.indicator hm) (hi.indicator hq),integral_indicator hm,
    integral_indicator hq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun p _ => integral_indicator (hs p))

lemma multiple_mass (h : Inputs (cellLaw α) P N M) (K : Finset ℤ) (a b : Time) :
    P.real (afterRecord N M b ⁻¹' multipleSet K a) =
      1 - voidProb K a * (1 + K.card * (a:ℝ)) := by
  have e := split_integral (after_meas h b) (integrable_const (1:ℝ) (μ:=P)) K a
  rw [integral_const,probReal_univ,one_smul] at e
  simp only [setIntegral_const,smul_eq_mul,mul_one,quiet_mass h] at e
  have hs := Finset.sum_congr (s₁:=tags K) rfl fun _ hp => single_mass h hp a b
  rw [hs,← Finset.mul_sum,tag_sum] at e
  linarith

end TetrominoDeposition.Cell
