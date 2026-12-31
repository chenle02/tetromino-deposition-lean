/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.MarkedNeighbours

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits}

lemma open_mass (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r : Time) (hv : v ≤ T) :
    (∫⁻ ω, ∑' i, openLabel u r T (parentRecord N B R ω) v i ∂P) = 1 := by
  let U := fun _ : ParentHistory => (1:ℝ≥0∞)
  have hu : Measurable U := measurable_const
  have he : ∀ᵐ ω ∂P, ∀ i, ¬ring (N ω) i v := ae_all_iff.mpr fun i => quiet_at h.1 i v
  have hg : (fun ω => ∑' i, openLabel u r T (parentRecord N B R ω) v i) =ᵐ[P]
      fun ω => incoming u r v U (parentRecord N B R ω) := by
    filter_upwards [(depth_and_good h.1).2,he] with ω hp ho
    apply tsum_congr
    intro i
    have hp' : good (parentRecord N B R ω).1.1 := hp
    simp only [openLabel,readOpen_eq hp' hv,indicator,descendants,mem_ofPred_eq,
      origin_no_launch hp' u r (ho i),U]
  rw [lintegral_congr_ae hg,incoming_mass h hr hu]
  simp [U]

lemma near_mass (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r : Time) (hv : v ≤ T) :
    (∫⁻ ω, ∑' i, nearLabels u r T (parentRecord N B R ω) v i ∂P) = 3 := by
  simp_rw [total_near]
  rw [lintegral_const_mul' _ _ (by norm_num),open_mass h hr u r hv,mul_one]

end TetrominoDeposition.Cell
