/-
Le Chen. Under a jointly stationary pair law and independent clocks, the bond difference of
the two flows at time r has the same mean at every bond; so the mean window sum is the window
length times the mean at bond 0. (M4e).
-/
module

public import TetrominoDeposition.Speed.FlowShift
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
  {ρ : Measure Pair} [IsProbabilityMeasure ρ]

/-- The bond difference of the two flows at bond i and time r. -/
def evolvedBond (N : Ω → Counts) (B : Ω → Bits) (r : Time) (i : ℤ) (z : Pair × Ω) : ℝ :=
  bondDiff (flowOf (N z.2) (B z.2) z.1.1 r) (flowOf (N z.2) (B z.2) z.1.2 r) i

/-- The shifted field and inputs. -/
def shiftedInput (N : Ω → Counts) (B : Ω → Bits) (i : ℤ) (z : Pair × Ω) :
    (ℤ → ℝ × ℝ) × (Counts × Marks) :=
  (shift i (gradPair z.1), (shift i (N z.2), shiftMarks i (marks (B z.2))))

lemma shift_zero' {A : Type} (v : Profile A) : shift 0 v = v := by
  funext x; simp [shift]

lemma shiftMarks_zero (m : Marks) : shiftMarks 0 m = m := by
  funext p; simp [shiftMarks]

/-- The law of the shifted field and inputs does not depend on the shift. -/
lemma shifted_law (hc : MarkedClocks α P N B) (hρ : JointlyStationary ρ) (i : ℤ) :
    (ρ.prod P).map (shiftedInput N B i) = (ρ.prod P).map (shiftedInput N B 0) := by
  have hin := cell_inputs hc
  have law : ∀ d : ℤ, (ρ.prod P).map (shiftedInput N B d) =
      (ρ.map gradPair).prod (P.map fun ω => (N ω, marks (B ω))) := by
    intro d
    have hs : Measurable (fun p : Pair => shift d (gradPair p)) :=
      Measurable.of_eval fun x => (measurable_pi_apply (x+d)).comp gradPair_measurable
    have hi := catalogue_input_shift hin d
    simp only [Function.comp_apply] at hi
    have e : shiftedInput N B d = Prod.map (fun p : Pair => shift d (gradPair p))
        (fun ω => (shift d (N ω), shiftMarks d (marks (B ω)))) := rfl
    rw [e, ← Measure.map_prod_map_of_aemeasurable _ _ hs.aemeasurable hi.aemeasurable_fst,
      (hρ.1 d).map_eq, hi.map_eq]
  rw [law i, law 0]

lemma shiftedInput_measurable (hc : MarkedClocks α P N B) (i : ℤ) :
    AEMeasurable (shiftedInput N B i) (ρ.prod P) := by
  have hin := cell_inputs hc
  have hi := catalogue_input_shift hin i
  simp only [Function.comp_apply] at hi
  have hs : Measurable (fun p : Pair => shift i (gradPair p)) :=
    Measurable.of_eval fun x => (measurable_pi_apply (x+i)).comp gradPair_measurable
  exact (hs.comp measurable_fst).aemeasurable.prodMk
    (hi.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

/-- Almost surely the bond difference reads off the shifted field and inputs. -/
lemma evolvedBond_ae (hc : MarkedClocks α P N B) (r : Time) (i : ℤ) :
    ∀ᵐ z ∂(ρ.prod P), evolvedBond N B r i z =
      (fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) => bondRead r q.1 q.2) (shiftedInput N B i z) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc.1)] with z hz
  exact bond_shift hz.1 z.1 r i

lemma evolvedBond_aemeasurable (hc : MarkedClocks α P N B) (r : Time) (i : ℤ) :
    AEMeasurable (evolvedBond N B r i) (ρ.prod P) :=
  (((bondRead_measurable r).comp_aemeasurable (shiftedInput_measurable hc i))).congr
    ((evolvedBond_ae hc r i).mono fun z hz => hz.symm)

/-- Every bond has the same mean bond difference. -/
theorem bond_stationary (hc : MarkedClocks α P N B) (hρ : JointlyStationary ρ) (r : Time)
    (i : ℤ) :
    ∫⁻ z, ENNReal.ofReal (evolvedBond N B r i z) ∂(ρ.prod P) =
      ∫⁻ z, ENNReal.ofReal (evolvedBond N B r 0 z) ∂(ρ.prod P) := by
  have hg : Measurable fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) =>
      ENNReal.ofReal (bondRead r q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (bondRead_measurable r)
  have key : ∀ d : ℤ, ∫⁻ z, ENNReal.ofReal (evolvedBond N B r d z) ∂(ρ.prod P) =
      ∫⁻ q, ENNReal.ofReal (bondRead r q.1 q.2) ∂((ρ.prod P).map (shiftedInput N B d)) := by
    intro d
    rw [lintegral_map' hg.aemeasurable (shiftedInput_measurable hc d)]
    refine lintegral_congr_ae ((evolvedBond_ae hc r d).mono fun z hz => ?_)
    simp only [hz]
  rw [key i, key 0, shifted_law hc hρ i]

/-- The mean window sum is the window length times the mean at bond 0. -/
theorem window_mean (hc : MarkedClocks α P N B) (hρ : JointlyStationary ρ) (r : Time) (L : ℕ) :
    ∫⁻ z, ENNReal.ofReal (windowSum L (flowOf (N z.2) (B z.2) z.1.1 r)
        (flowOf (N z.2) (B z.2) z.1.2 r)) ∂(ρ.prod P) =
      (2 * L : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (evolvedBond N B r 0 z) ∂(ρ.prod P) := by
  unfold windowSum
  have hm : ∀ i ∈ Finset.Ico (-(L:ℤ)) L, AEMeasurable
      (fun z : Pair × Ω => ENNReal.ofReal (evolvedBond N B r i z)) (ρ.prod P) :=
    fun i _ => ENNReal.measurable_ofReal.comp_aemeasurable (evolvedBond_aemeasurable hc r i)
  rw [lintegral_congr fun z => ENNReal.ofReal_sum_of_nonneg fun i _ => bondDiff_nonneg _ _ _]
  change ∫⁻ z, ∑ i ∈ Finset.Ico (-(L:ℤ)) L, ENNReal.ofReal (evolvedBond N B r i z) ∂(ρ.prod P) = _
  rw [lintegral_finsetSum' _ hm]
  simp_rw [bond_stationary hc hρ r]
  rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
  congr 1
  rw [show (L:ℤ) - -(L:ℤ) = ((2 * L : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast
  ring

end TetrominoDeposition.Speed
