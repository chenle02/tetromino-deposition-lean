/-
T:sh-order U1. The two Dirac laws and their physical heights. The
independence argument follows Mix/PathSumCount.lean.
-/
module

public import TetrominoDeposition.TwoPieces.ShJarTarget
public import TetrominoDeposition.LineVariance.LineModelProof

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.TwoPieces
open Graphical LineVariance

namespace ShJar

lemma least_dirac (g : Mark) : leastMass (Measure.dirac g) = 1 := by
  obtain ⟨pos, h, eq⟩ := (jar_parameters (Measure.dirac g)).least.1
  rw [← eq] at pos ⊢
  by_cases e : g = h
  · simp [measureReal_def, e]
  · simp [measureReal_def, e] at pos

/-- Installing the same mark at every ring supplies the G0 inputs on the
original clock space. -/
lemma inputs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) (g : Mark) :
    Inputs (Measure.dirac g) P N (fun _ _ => g) := by
  refine ⟨h, measurable_const, indepFun_const_right _ _, ?_,
    fun _ => hasLaw_dirac_of_ae_eq EventuallyEq.rfl⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A _
  by_cases all : ∀ i ∈ S, g ∈ A i
  · have e (i) (hi : i ∈ S) : P ((fun _ : Ω => g) ⁻¹' A i) = 1 := by
      rw [preimage_const_of_mem (all i hi), measure_univ]
    rw [Finset.prod_congr rfl e, Finset.prod_const_one]
    exact (congrArg P (eq_univ_of_forall fun _ => mem_iInter₂.mpr all)).trans measure_univ
  · push Not at all
    obtain ⟨i, hi, hg⟩ := all
    have hz : (fun _ : Ω => g) ⁻¹' A i = ∅ := preimage_const_of_notMem hg
    rw [Finset.prod_eq_zero hi (by rw [hz, measure_empty])]
    exact measure_mono_null (biInter_subset_of_mem hi) (by rw [hz, measure_empty])

theorem square_raise (j : ℤ) (hj : j ∈ footprint squareMark) (v : Profile ℕ) :
    squareRule squareMark j v = raise squareMark j v := by
  have hr : readers squareMark = {0, 1} := by decide
  have h0 : cost squareMark 0 = 0 := by decide
  have h1 : cost squareMark 1 = 0 := by decide
  have hs : ∀ j ∈ footprint squareMark, (rows squareMark j).sup id = 1 := by decide
  rw [raise, hs j hj, landing, hr, Finset.sup_insert, Finset.sup_singleton, h0, h1]
  simp only [squareRule, Nat.sub_zero]

theorem bar_raise (j : ℤ) (hj : j ∈ footprint barMark) (v : Profile ℕ) :
    barRule barMark j v = raise barMark j v := by
  have hr : readers barMark = {-1, 0, 1} := by decide
  have hm : cost barMark (-1) = 1 := by decide
  have h0 : cost barMark 0 = 0 := by decide
  have h1 : cost barMark 1 = 1 := by decide
  have hs : ∀ j ∈ footprint barMark, (rows barMark j).sup id = 3 := by decide
  rw [raise, hs j hj, landing, hr, Finset.sup_insert, Finset.sup_insert,
    Finset.sup_singleton, hm, h0, h1]
  simp only [barRule]
  omega

/-- With one constant mark, only the rule on its footprint matters. -/
theorem solution_iff {rule : Rule ℕ} {g : Mark}
    (hr : ∀ j ∈ footprint g, ∀ v, rule g j v = raise g j v) (n : Counts) (s : Time)
    (h : Profile ℕ) (H : Time → Profile ℕ) :
    Solution rule n (fun _ => g) s h H ↔ Solution raise n (fun _ => g) s h H := by
  constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨a, b, c, ?_⟩ <;>
    intro u hu i g' hf j hj <;> obtain rfl : g = g' := hf.2
  · rw [d u hu i _ hf j hj, hr j hj]
  · rw [d u hu i _ hf j hj, hr j hj]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The general construction, for the constant mark, is a flat solution. -/
theorem flat_solution {rule : Rule ℕ} {g : Mark}
    (hr : ∀ j ∈ footprint g, ∀ v, rule g j v = raise g j v) {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N) :
    PieceFlatSolution rule g P N (fun ω => flow raise (N ω) (fun _ => g) 0 0) := by
  refine ⟨fun t x => ?_, ?_⟩
  · obtain ⟨read, hm, he⟩ := flow_causal reads_raise 0 t x
    refine ⟨fun c => read ((c, fun p => if p.2 < c p.1 t then g else (19, false)), 0), ?_, ?_⟩
    · refine hm.comp ((measurable_id.prodMk (Measurable.of_eval fun p => ?_)).prodMk
        measurable_const)
      exact Measurable.ite (measurableSet_lt measurable_const
        ((measurable_pi_apply t).comp (measurable_pi_apply p.1))) measurable_const measurable_const
    · intro ω
      refine (he _ _ _).trans ?_
      simp only [stopped, min_self]
  · filter_upwards [(depth_and_good hN).2] with ω hω
    have h := (flow_evolves reads_raise hω (fun _ => g)).1 0 0
    exact ⟨(solution_iff hr _ _ _ _).2 h.1, fun H' h' => h.2 H' ((solution_iff hr _ _ _ _).1 h')⟩

/-- Every flat solution of the statement is almost surely the general one. -/
theorem flat_unique {rule : Rule ℕ} {g : Mark}
    (hr : ∀ j ∈ footprint g, ∀ v, rule g j v = raise g j v) {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N)
    {H : Ω → Time → Profile ℕ} (hH : PieceFlatSolution rule g P N H) :
    ∀ᵐ ω ∂P, H ω = flow raise (N ω) (fun _ => g) 0 0 := by
  filter_upwards [hH.2, (flat_solution hr hN).2] with ω h h'
  exact (h.2 _ h'.1).symm

end ShJar

theorem shJarParameters : ShJarParameters :=
  ⟨ShJar.least_dirac _, by simp [squareMark, logPower],
    ShJar.least_dirac _, by simp [barMark, logPower]⟩

end TetrominoDeposition.TwoPieces
