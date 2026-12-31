/-
Le Chen. Pass from charges on finite sets to arbitrary offending shells. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.ProductMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)
open scoped Classical

variable {M : Measure Copies} {U : Readers} {B : ℝ → ℝ}
  {ρ Z D A ε d e n : ℝ}

lemma excess_meas (hl : LocalTests B M U) (hD : 1 ≤ D) :
    MeasurableSet (excess U ρ Z D d e n ε) := by
  let R := indices d e n
  have h : Measurable fun z => (R.filter (fun j => z ∉ good U ρ Z D j)).card := by
    simp only [Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
      (hl.split D hD ρ Z 1 j).2.2.2.1.compl measurable_const measurable_const
  exact measurableSet_lt measurable_const
    ((measurable_of_countable (f := fun k : ℕ => (k : ℝ))).comp h)

def overflow (U : Readers) (D ρ Z ε : ℝ) (R : Finset ℕ) (F : Finset Band) : Set Copies :=
  {z | ε * (R.card : ℝ) < charges U D ρ Z R F z}

lemma overflow_mono (R : Finset ℕ) : Monotone (overflow U D ρ Z ε R) := by
  intro F H hs z hz
  have hc : charges U D ρ Z R F z ≤ charges U D ρ Z R H z :=
    Finset.sum_le_sum_of_subset hs
  exact lt_of_lt_of_le hz ((Nat.cast_le (α := ℝ)).mpr hc)

/-- Pick one offending shell per failed radius. This choice is pointwise
only and is never used to assert independence. -/
lemma excess_subset :
    excess U ρ Z D d e n ε ⊆ ⋃ F, overflow U D ρ Z ε (indices d e n) F := by
  intro z hz
  let R := indices d e n
  let E := R.filter fun j => z ∉ good U ρ Z D j
  let S := fun I => R.filter fun j => allowance ρ Z I j < vector U D I z j
  have hw : ∀ j : E, ∃ I, j.val ∈ S I := by
    intro j
    obtain ⟨hj,hx⟩ := Finset.mem_filter.mp j.property
    obtain ⟨I,hI⟩ := not_forall.mp hx
    exact ⟨I, Finset.mem_filter.mpr ⟨hj,not_le.mp hI⟩⟩
  let F := E.attach.image fun j => (hw j).choose
  have hs : E ⊆ F.biUnion S := by
    intro j hj
    let i : E := ⟨j,hj⟩
    exact Finset.mem_biUnion.mpr ⟨(hw i).choose,
      Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩, (hw i).choose_spec⟩
  have hc : E.card ≤ charges U D ρ Z R F z :=
    (Finset.card_le_card hs).trans (Finset.card_biUnion_le (s := F) (t := S))
  refine mem_iUnion.mpr ⟨F, ?_⟩
  exact lt_of_lt_of_le hz ((Nat.cast_le (α := ℝ)).mpr hc)

variable [IsProbabilityMeasure M]

lemma overflow_bound (hl : LocalTests B M U) (hD : 1 ≤ D) (hA : 0 ≤ A)
    (R : Finset ℕ) (F : Finset Band)
    (h : (∫ z, moment U D ρ Z A R F z ∂M) ≤ Real.exp R.card) :
    M.real (overflow U D ρ Z ε R F) ≤ Real.exp ((1-A*ε)*R.card) := by
  let b := Real.exp (A*(ε*R.card))
  have ht := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
    (fun _ => (Real.exp_pos _).le)) (moment_integrable hl hD hA R F (ρ := ρ) (Z := Z)) b
  have hs : overflow U D ρ Z ε R F ⊆ {x | b ≤ moment U D ρ Z A R F x} :=
    fun _ hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) hA)
  apply (measureReal_mono hs).trans
  rw [show (1-A*ε)*R.card = R.card - A*(ε*R.card) by ring, Real.exp_sub,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact ht.trans h

lemma excess_bound (hl : LocalTests B M U) (he : Exponential M U)
    (hρ : 0 < ρ) (hA : 0 ≤ A) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D → ∀ d e n ε,
      M.real (excess U ρ Z D d e n ε) ≤ Real.exp ((1-A*ε)*(indices d e n).card) := by
  obtain ⟨Z₀,h₀,hb⟩ := moment_bound hl he hρ hA
  refine ⟨Z₀,h₀,?_⟩
  intro Z hZ D hD d e n ε
  apply (measureReal_mono excess_subset).trans
  apply ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
  rw [(overflow_mono (U := U) (D := D) (ρ := ρ) (Z := Z) (ε := ε)
    (indices d e n)).directed_le.measure_iUnion]
  apply iSup_le
  intro F
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr
    (overflow_bound hl hD hA _ F (hb Z hZ D hD _ F))

end TetrominoDeposition.Shells.Variables
