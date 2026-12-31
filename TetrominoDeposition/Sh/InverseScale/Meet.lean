/-
Le Chen. T:sh-order. The mean deviation of the flat height from the spatial
difference and the chance of a far start. Book, Chapter 20. Adapted from
Cell.FixedMeetLower.Replay, Sample, Comparison and Closure.
-/
module

public import TetrominoDeposition.Sh.InverseScale.MeetPaths
public import TetrominoDeposition.Cell.FixedMeetLower.Comparison
public import TetrominoDeposition.Cell.FixedMeetLower.Minimum
public import TetrominoDeposition.Cell.Uncoloured
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell Cell.MeetBound

variable {k : ℕ} {s : Time} {n : Counts} {S U : Set Point} {y : ℤ} {a : ℝ}

/-- Grid records that force a height above a, for every choice of clocks. -/
def Forced (s : Time) (k : ℕ) (y : ℤ) (a : ℝ) : Set (Index k → Bool) :=
  {x | ∀ n, good n → bits s k n full = x → a < flat n s y}

lemma accepts_good (hn : good n) (h : Good n s y a S) :
    Accepts true (ask s k S) (bits s k n full) := by
  obtain ⟨x, q, hS, _⟩ := h
  apply (ask_iff _).mpr
  rintro i ⟨t, ht, hp⟩
  exact (bits_iff hn i).mpr ⟨t, ht, (hS.2.1 _ hp).2.1⟩

lemma enough {N : Counts} (h : Good N s y a S) (hf : Fits s k S) {x : Index k → Bool}
    (ha : Accepts true (ask s k S) x) : x ∈ Forced s k y a := by
  rintro n hn rfl
  obtain ⟨f, ht, ho⟩ := replay hn hf ha
  obtain ⟨_, _, hr, hq, _⟩ := h
  exact hq.trans_le (hr.2.2 n hn f s ht ho)

def tests (s : Time) (m : ℕ) (a : ℝ) (k : ℕ) : Set (Bool → Test k) :=
  {c | Separate c ∧ ∀ j x, Accepts true (c j) x → x ∈ Forced s k (site m j) a}

def both (s : Time) (m : ℕ) (a : ℝ) (k : ℕ) : Set (Index k → Bool) :=
  {x | Succeeds true (tests s m a k) (fun _ => x)}

lemma good_fit (h : Good n s y a S) : ∀ᶠ k in atTop, Fits s k S := by
  obtain ⟨_, _, hr, _⟩ := h
  exact fits hr.1 (fun i hi => (hr.2.1 i hi).1)

lemma eventually_both (hn : good n) {m : ℕ} (hs : Good n s 0 a S) (hu : Good n s m a U)
    (hd : Disjoint S U) : ∀ᶠ k in atTop, bits s k n full ∈ both s m a k := by
  have joined : ∀ᶠ k in atTop, Fits s k (S ∪ U) := by
    obtain ⟨_, _, hr, _⟩ := hs
    obtain ⟨_, _, hr', _⟩ := hu
    exact fits (hr.1.union hr'.1) fun p hp =>
      hp.elim (fun h => (hr.2.1 p h).1) fun h => (hr'.2.1 p h).1
  filter_upwards [good_fit hs, good_fit hu, joined] with k hS hU hB
  let c : Bool → Test k := fun j => if j then ask s k S else ask s k U
  have sep : Separate c := by
    have test : ∀ V, ∀ i : Index k, ask s k V i ≠ none → Used s V i := by
      intro V i hi
      by_contra h
      simp [ask, h] at hi
    intro i j l hj hl
    cases j <;> cases l
    · rfl
    · exact (separate_bits hB hd i (test S i hl) (test U i hj)).elim
    · exact (separate_bits hB hd i (test S i hj) (test U i hl)).elim
    · rfl
  refine ⟨c, ⟨sep, ?_⟩, ?_⟩
  · rintro (_ | _) x h
    · exact enough hu hU h
    · exact enough hs hS h
  · rintro (_ | _)
    · exact accepts_good hn hu
    · exact accepts_good hn hs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- A constant family is independent. -/
lemma fixed_indep {ι β : Type*} [MeasurableSpace β] (c : β) :
    iIndepFun (fun (_ : ι) (_ : Ω) => c) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A _
  by_cases hs : ∀ i ∈ S, c ∈ A i
  · have e : ∀ i ∈ S, (fun _ : Ω => c) ⁻¹' A i = univ := fun i hi =>
      preimage_const_of_mem (hs i hi)
    have h₁ : P (⋂ i ∈ S, (fun _ : Ω => c) ⁻¹' A i) = 1 := by
      rw [iInter₂_congr e]
      simp
    have h₂ : ∏ i ∈ S, P ((fun _ : Ω => c) ⁻¹' A i) = 1 :=
      Finset.prod_eq_one fun i hi => by rw [e i hi, measure_univ]
    exact h₁.trans h₂.symm
  · push Not at hs
    obtain ⟨i, hi, hc⟩ := hs
    have e : P ((fun _ : Ω => c) ⁻¹' A i) = 0 := by
      rw [preimage_const_of_notMem hc, measure_empty]
    have h₁ : P (⋂ i ∈ S, (fun _ : Ω => c) ⁻¹' A i) = 0 :=
      measure_mono_null (iInter₂_subset i hi) e
    exact h₁.trans (Finset.prod_eq_zero hi e).symm

/-- Rate one clocks with the constant mark of the square. -/
lemma square_marks (h : Clocks P N) : MarkedClocks 1 P N (fun _ => full) :=
  all_true (μ := Measure.dirac (cell true)) (B := fun _ _ => cell true)
    (by
      refine ⟨h, measurable_const, indepFun_const_right _ _, fixed_indep _, fun j => ?_⟩
      exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩)

lemma finite_bound (hc : Clocks P N) (s : Time) (m : ℕ) (a : ℝ) (k : ℕ) :
    P.real (sample s k N (fun _ => full) ⁻¹' both s m a k) ≤
      P.real {ω | a < flat (N ω) s 0} * P.real {ω | a < flat (N ω) s m} := by
  let X := sample s k N (fun _ => full)
  have hm : Measurable X := sample_meas (square_marks hc) s k
  let μ := fun i => P.map (fun ω => X ω i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply i).comp hm).aemeasurable).mpr
      inferInstance
  have he : P.map X = Measure.pi μ :=
    (sample_indep (square_marks hc) s k).map_fun_eq_pi_map (fun _ => hm.eval.aemeasurable)
  have law (D : Set (Index k → Bool)) : P.real (X ⁻¹' D) = (Measure.pi μ).real D := by
    rw [← he, measureReal_def, measureReal_def,
      Measure.map_apply hm (to_countable _).measurableSet]
  have bound (y : ℤ) : (Measure.pi μ).real (Forced s k y a) ≤ P.real {ω | a < flat (N ω) s y} := by
    rw [← law]
    apply real_event_le
    filter_upwards [(depth_and_good hc).2] with ω hn h
    exact h (N ω) hn rfl
  have hb := (certificateComparison (Index k) Bool (fun _ => Bool) μ true (tests s m a k)
    (fun _ h => h.1)).2.1 (fun j => Forced s k (site m j) a) (fun _ h => h.2)
  rw [Fintype.prod_bool] at hb
  rw [law]
  refine le_trans ?_ (mul_le_mul (bound 0) (bound m) measureReal_nonneg measureReal_nonneg)
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hb

/-- Both heights exceed a with at most the product probability plus the chance of a far start. -/
lemma joint_bound (hc : Clocks P N) (s : Time) (m : ℕ) (a : ℝ) :
    let M := fun y : ℤ => {ω | stray (N ω) s y (((m : ℝ) - 1) / 2)}
    P.real {ω | a < flat (N ω) s 0 ∧ a < flat (N ω) s m} ≤
      P.real {ω | a < flat (N ω) s 0} * P.real {ω | a < flat (N ω) s m} +
        (P.real (M 0) + P.real (M m)) := by
  intro M
  let D := fun k => sample s k N (fun _ => full) ⁻¹' both s m a k
  let E := {ω | ∀ᶠ k in atTop, ω ∈ D k}
  have hb := (limit_bound (P := P) E D _
    (fun k => sample_meas (square_marks hc) s k (to_countable _).measurableSet)
    (fun k _ => finite_bound hc s m a k) (Eventually.of_forall fun _ => Iff.rfl)).2
  refine le_trans (b := P.real (E ∪ (M 0 ∪ M m))) (real_event_le ?_)
    ((measureReal_union_le _ _).trans (add_le_add hb (measureReal_union_le _ _)))
  filter_upwards [(depth_and_good hc).2] with ω hn h
  by_cases he : ω ∈ M 0 ∪ M m
  · exact .inr he
  obtain ⟨S, U, hS, hU, hd⟩ := disjoint_winners hn m h.1 h.2 (fun hx => he (.inl hx))
    (fun hx => he (.inr hx))
  exact .inl (eventually_both hn hS hU hd)

/-- **The meeting bound.** The two heights have one law. -/
theorem deviation_le (hc : Clocks P N) (s : Time) (m : ℕ)
    (hd : IdentDistrib (fun ω => flat (N ω) s m) (fun ω => flat (N ω) s 0) P P)
    (hi : Integrable (fun ω => flat (N ω) s 0) P)
    (hf : Integrable (factor P fun ω => flat (N ω) s 0)) :
    (∫ ω, |flat (N ω) s 0 - ∫ w, flat (N w) s 0 ∂P| ∂P) -
        (∫ ω, |flat (N ω) s m - flat (N ω) s 0| ∂P) ≤
      2 * (∫ z, factor P (fun ω => flat (N ω) s 0) z) *
        Real.sqrt (P.real {ω | stray (N ω) s 0 (((m : ℝ) - 1) / 2)} +
          P.real {ω | stray (N ω) s m (((m : ℝ) - 1) / 2)}) := by
  have hn (y : ℤ) : 0 ≤ᵐ[P] fun ω => flat (N ω) s y := by
    filter_upwards [(depth_and_good hc).2] with ω hg
    exact flat_nonneg hg s y
  refine centered hi (hd.symm.integrable_iff.mp hi) (hn 0) (hn m) hd.integral_eq
    (add_nonneg measureReal_nonneg measureReal_nonneg) hf ?_
  intro z
  have ht : P.real {ω | z < flat (N ω) s m} = P.real {ω | z < flat (N ω) s 0} := by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (hd.measure_mem_eq (measurableSet_Ioi (a := z)))
  have h := joint_bound hc s m z
  rw [ht] at h
  exact h

end TetrominoDeposition.Sh.InverseScale
