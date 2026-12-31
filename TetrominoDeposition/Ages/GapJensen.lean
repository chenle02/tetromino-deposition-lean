/-
Le Chen. The decrease of the dyadic energy controls adjacent increments uniformly over all
starting sites. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapJensenEnergy
public import TetrominoDeposition.Ages.GapJensenBound
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)}

lemma gap_defect_energy (hl : X.FlatLimit ν) (hv : X.Invariant ν)
    (b : ℝ) (n : ℕ) (i : ℤ) :
    let F := fun P => gapDefect (gapIncrement b n i P) (gapIncrement b n (i+2^n) P)
    Integrable F ν ∧ (∫ P, F P ∂ν) = gapEnergy ν b n - gapEnergy ν b (n+1) := by
  obtain ⟨hi,he⟩ := gap_average_energy hl hv b n i
  obtain ⟨hi',he'⟩ := gap_increment_energy hl hv b (n+1) i
  simp_rw [gap_increment_double] at hi' he'
  refine ⟨hi.sub hi',?_⟩
  dsimp only [gapDefect]
  rw [integral_sub hi hi',he,he']

lemma gap_energy_anti (hl : X.FlatLimit ν) (hv : X.Invariant ν) (b : ℝ) :
    Antitone (gapEnergy ν b) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← sub_nonneg,← (gap_defect_energy hl hv b n 0).2]
  exact integral_nonneg fun _ => gap_defect_nonneg _ _

lemma gap_energy_lower (hl : X.FlatLimit ν) (hv : X.Invariant ν) (b : ℝ) (n : ℕ) :
    (∫ P, |gapSlope b n P| ∂ν) ≤ gapEnergy ν b n := by
  refine integral_mono (gap_slope_integrable hv b n).abs (gap_energy_integrable hl hv b n)
    (fun P => Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs]
  exact le_add_of_nonneg_left zero_le_one

lemma gap_jensen {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {ν : Measure (Profile ℝ)} {b : ℝ} {n : ℕ},
      X.FlatLimit ν → X.Invariant ν → 0 < b → gapEnergy ν b n ≤ C →
      gapEnergy ν b n - gapEnergy ν b (n+1) ≤ δ → ∀ i : ℤ,
      ν.real {P | ε < |gapIncrement b n i P - gapIncrement b n (i+2^n) P|} ≤ ε := by
  let L := C/(ε/2)
  have hL : 0 < L := div_pos hC (half_pos he)
  refine ⟨ε^2/(8*L^3)*(ε/2),by positivity,?_⟩
  intro Ω _ X ν b n hl hv _ hb hd i
  let _ := hl.1
  obtain ⟨hi,ha⟩ := gap_average_energy hl hv b n i
  obtain ⟨hj,hj'⟩ := gap_defect_energy hl hv b n i
  refine gap_defect_probability hL he hi hj (ha.trans_le ?_) (hj'.trans_le hd)
  exact hb.trans_eq (div_mul_cancel₀ C (half_pos he).ne').symm

end TetrominoDeposition.Ages.Diagram
