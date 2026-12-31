/-
Le Chen. Count the tests and allow an arbitrary exceptional set. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Data
public import TetrominoDeposition.Shells.Diameter.ConcentrationCenter

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {Ω : Type*} [MeasurableSpace Ω]

lemma tally_cap {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (Y B : Set Ω)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : Integrable f P)
    (hall : ∀ ω, f ω ≤ b) (h : ∀ᵐ ω ∂P, ω ∉ B → f ω ≤ a) :
    (∫ ω in Y, f ω ∂P) ≤ a * P.real Y + b * P.real B := by
  have hm := measurableSet_toMeasurable P B
  have hi' : Integrable ((toMeasurable P B).indicator (fun _ => b)) (P.restrict Y) :=
    (integrable_const _).indicator hm
  calc
    _ ≤ ∫ ω in Y, a + (toMeasurable P B).indicator (fun _ => b) ω ∂P := by
      apply integral_mono_ae hi.integrableOn ((integrable_const _).add hi')
      filter_upwards [ae_restrict_of_ae h] with ω hω
      rw [Pi.add_apply]
      by_cases hw : ω ∈ toMeasurable P B
      · rw [indicator_of_mem hw]
        exact (hall ω).trans (le_add_of_nonneg_left ha)
      rw [indicator_of_notMem hw,add_zero]
      exact hω (fun hB => hw (subset_toMeasurable P B hB))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hi', setIntegral_indicator hm,
        setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_comm a,mul_comm b]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hb)
      exact (measureReal_mono inter_subset_right (measure_ne_top P _)).trans_eq
        (congrArg ENNReal.toReal (measure_toMeasurable B))

variable {ι : Type} (I : Finset ι) (E : ι → Set AxisZ)

def tallyCount (X : AxisZ) : ℝ :=
  ∑ i ∈ I, (E i).indicator (fun _ => (1:ℝ)) X

open scoped Classical in
lemma tallyCount_eq (X : AxisZ) :
    tallyCount I E X = ((I.filter fun i => X ∈ E i).card : ℝ) := by
  simp only [tallyCount,indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

open scoped Classical in
lemma tallyCount_ge (X : AxisZ) {L : Finset ι} (hL : L ⊆ I) (h : ∀ i ∈ L, X ∈ E i) :
    (L.card : ℝ) ≤ tallyCount I E X := by
  rw [tallyCount_eq]
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  exact fun i hi => Finset.mem_filter.mpr ⟨hL hi,h i hi⟩

lemma Data.tally_expect (D : Data Ω) (he : ∀ i ∈ I, MeasurableSet (E i)) :
    Integrable (fun ω => tallyCount I E (D.read ω)) D.law ∧
    (∫ ω, tallyCount I E (D.read ω) ∂D.law) = ∑ i ∈ I, D.μ.real (E i) := by
  have hi (i) (h : i ∈ I) : Integrable
      (fun ω => (E i).indicator (fun _ => (1:ℝ)) (D.read ω)) D.law :=
    (integrable_const (1:ℝ)).indicator (D.meas (he i h))
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold tallyCount
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [D.transport (he i h)]
  exact integral_indicator_one (D.meas (he i h))

end TetrominoDeposition.Shells.Diameter
