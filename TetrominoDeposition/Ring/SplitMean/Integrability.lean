/-
Le Chen. Integrability with a fixed exterior record. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitMean.Prices
public import TetrominoDeposition.Ring.SplitMean.Length
public import TetrominoDeposition.Ring.SplittingClosure
public import TetrominoDeposition.Ring.PoissonBounds
public import TetrominoDeposition.Ring.CountLaw
public import TetrominoDeposition.Graphical.Regular
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.SplitMean

open Graphical

variable {L : ℕ} [NeZero L] {T : Time}
  {A : Set (ZMod (2*L))} {D : List (Background (2*L))}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {θ : unitInterval}
  {N : Ω → Counts} {B : Ω → Cell.Bits} {U : Ω → JarRows (2*L)}

/-- A deterministic floor, measurability and integrability for each input law.
The times queried by the program are fixed here, before choosing ω. -/
lemma integrable_top (hL : 3 ≤ L) (hd : fixedOutside A T D)
    (h : SplitInputs θ μ P N B U) (f g : Surface (2*L)) :
    let X := fun ω => ArcGain.top f g (pairedWord A T D (N ω) (B ω) (U ω))
    (∀ ω, f 0 + g 0 ≤ X ω) ∧ Measurable X ∧ Integrable X P := by
  intro X
  have lo (ω : Ω) : f 0 + g 0 ≤ X ω := (top_bounds (fits hL _) f g).1
  have mx : Measurable X := by
    apply measurable_of_Ioi
    intro s
    have E : X ⁻¹' Set.Ioi s =
        {ω | wins none f g s (pairedWord A T D (N ω) (B ω) (U ω))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, X,
        top_peak (fits hL _), win_peak (fits hL _)]
    rw [E]
    exact (program_probability h T A D none f g s).1
  refine ⟨lo, mx, ?_⟩
  have hn := (poisson_memLp (choices_law h).1.eval
    (total_law (2*L) h.1.1 T)).integrable one_le_two
  let c := |f 0 + g 0| + |peak f + peak g| + 8 * D.length
  refine ((integrable_const c).add (hn.const_mul 8)).mono' mx.aestronglyMeasurable ?_
  filter_upwards [regular_ae h.1.1] with ω hω
  let w := pairedWord A T D (N ω) (B ω) (U ω)
  have hl : (w.length : ℝ) ≤ 2 * ((total (sites (2*L) (N ω)) T : ℝ) + D.length) := by
    exact_mod_cast paired_length hd hω (B ω) (U ω)
  have hi : X ω ≤ peak f + peak g + 4 * (w.length : ℝ) :=
    (top_bounds (fits hL w) f g).2
  change ‖X ω‖ ≤ c + 8 * (total (sites (2*L) (N ω)) T : ℝ)
  rw [Real.norm_eq_abs, abs_le]
  unfold c
  constructor
  · linarith only [lo ω, neg_abs_le (f 0 + g 0), abs_nonneg (peak f + peak g),
      Nat.cast_nonneg (α := ℝ) D.length, Nat.cast_nonneg (α := ℝ) (total (sites (2*L) (N ω)) T)]
  · linarith only [hi, hl, le_abs_self (peak f + peak g), abs_nonneg (f 0 + g 0)]

end TetrominoDeposition.Ring.SplitMean
