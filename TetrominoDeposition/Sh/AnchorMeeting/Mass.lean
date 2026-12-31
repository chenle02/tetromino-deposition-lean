/-
Le Chen. T:sh-order. Translation, mass and capped mass on a sloped line. Book,
Chapters 13 and 20.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Selection
public import TetrominoDeposition.Sh.AnchorMeeting.Reader
public import TetrominoDeposition.Cell.FiniteDescendants

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting

open Graphical Cell Cell.Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {r t : Time} {n : Counts} {U : Counts → ℝ≥0∞}

lemma shifted (h : Clocks P N) (d : ℤ) : IdentDistrib (shift d ∘ N) N P P :=
  independent_family (h.2.2.1.precomp (g := fun i => i+d) (fun _ _ => add_right_cancel))
    h.2.2.1 (fun _ => h.1.eval) (fun _ => h.1.eval) fun i => site_law h h (i+d) i

lemma origin_shift (hn : good n) (u : ℝ) (hr : r ≤ t) (i d : ℤ) :
    origin u r t (shift d n) i = anchorAncestor u r t n (i+d) - d := by
  rw [origin_eq (TwoProfiles.good_shift hn d)]
  simpa only [add_sub_cancel_right] using ancestor_shift hn u hr (i+d) d

def received (u : ℝ) (r t : Time) (U : Counts → ℝ≥0∞) (n : Counts) :=
  ∑' i : ℤ, (anchorDescendants u r t n).indicator (fun j => U (shift j n)) i

def sent (u : ℝ) (r t : Time) (U : Counts → ℝ≥0∞) (i : ℤ) (n : Counts) :=
  if origin u r t n 0 = -i then U n else 0

lemma total_sent (u : ℝ) (r t : Time) (U : Counts → ℝ≥0∞) (n : Counts) :
    ∑' i : ℤ, sent u r t U i n = U n := by
  rw [tsum_eq_single (-(origin u r t n 0))]
  · simp [sent]
  intro i hi
  exact ite_eq_right (by omega : origin u r t n 0 ≠ -i)

lemma received_eq (hn : good n) (u : ℝ) (hr : r ≤ t) (U : Counts → ℝ≥0∞) :
    received u r t U n = ∑' i : ℤ, sent u r t U i (shift i n) := by
  apply tsum_congr
  intro i
  have he : i ∈ anchorDescendants u r t n ↔ anchorAncestor u r t n i - i = -i := by
    change anchorAncestor u r t n i = 0 ↔ _
    omega
  simp only [sent,origin_shift hn u hr,zero_add,indicator,he]

/-- E:jar-mass, with a measurable representative of the sum for the
conversions to integrable real counts. -/
lemma transfer (h : Clocks P N) (u : ℝ) (hr : r ≤ t) (hU : Measurable U) :
    AEMeasurable (received u r t U ∘ N) P ∧
    (∫⁻ ω, received u r t U (N ω) ∂P) = ∫⁻ ω, U (N ω) ∂P := by
  have hf (i : ℤ) : Measurable (sent u r t U i) :=
    Measurable.ite (measurableSet_eq_fun (origin_meas u r t).eval measurable_const)
      hU measurable_const
  have hd (i : ℤ) := (shifted h i).comp (hf i)
  have he : received u r t U ∘ N =ᵐ[P] fun ω => ∑' i : ℤ, sent u r t U i (shift i (N ω)) :=
    (depth_and_good h).2.mono fun _ hn => received_eq hn u hr U
  constructor
  · refine AEMeasurable.congr ?_ he.symm
    exact (Measurable.tsum fun i => (hf i).comp
      ((Measurable.of_eval fun j => measurable_pi_apply (j+i)).comp h.1)).aemeasurable
  · change (∫⁻ ω, (received u r t U ∘ N) ω ∂P) = _
    rw [lintegral_congr_ae he]
    calc
      _ = ∫⁻ ω, ∑' i : ℤ, sent u r t U i (N ω) ∂P := by
        change (∫⁻ ω, ∑' i : ℤ, (sent u r t U i ∘ shift i ∘ N) ω ∂P) =
          ∫⁻ ω, ∑' i : ℤ, (sent u r t U i ∘ N) ω ∂P
        rw [lintegral_tsum fun i => (hd i).aemeasurable_fst,
          lintegral_tsum fun i => (hd i).aemeasurable_snd]
        exact tsum_congr fun i => (hd i).lintegral_eq
      _ = _ := lintegral_congr fun ω => total_sent u r t U (N ω)

lemma finite_interval (h : Clocks P N) (u : ℝ) (hr : r ≤ t) :
    ∀ᵐ ω ∂P, (anchorDescendants u r t (N ω)).Finite ∧
      OrdConnected (anchorDescendants u r t (N ω)) := by
  obtain ⟨hm,hi⟩ := transfer h u hr (measurable_const (a:=(1:ℝ≥0∞)))
  have hf := ae_lt_top' hm (by simp only [comp_apply]; rw [hi]; simp)
  filter_upwards [hf,(depth_and_good h).2] with ω hw hn
  refine ⟨?_,(ordConnected_singleton (a:=(0:ℤ))).preimage_mono (ancestor_mono hn u r t)⟩
  simpa only [comp_apply,received,mass_of_count,ENat.toENNReal_lt_top,encard_lt_top_iff] using hw

omit [IsProbabilityMeasure P] in
lemma real_count {f : Ω → ℝ≥0∞} {g : Ω → ℕ} {a : ℝ≥0∞}
    (hm : AEMeasurable f P) (hi : (∫⁻ ω, f ω ∂P) = a) (ha : a ≠ ∞)
    (he : ∀ᵐ ω ∂P, f ω = (g ω : ℝ≥0∞)) :
    Integrable (fun ω => (g ω : ℝ)) P ∧ (∫ ω, (g ω : ℝ) ∂P) = a.toReal := by
  have hf : (∫⁻ ω, f ω ∂P) ≠ ∞ := hi ▸ ha
  have eq : (fun ω => (f ω).toReal) =ᵐ[P] fun ω => (g ω : ℝ) :=
    he.mono fun _ h => (congrArg ENNReal.toReal h).trans (ENNReal.toReal_natCast _)
  refine ⟨(integrable_toReal_of_lintegral_ne_top hm hf).congr eq, ?_⟩
  rw [← integral_congr_ae eq, integral_toReal hm (ae_lt_top' hm hf), hi]

lemma mean_one (h : Clocks P N) (u : ℝ) (hr : r ≤ t) :
    let D := anchorDescendants u r t ∘ N
    Integrable (fun ω => ((D ω).ncard : ℝ)) P ∧ (∫ ω, ((D ω).ncard : ℝ) ∂P) = 1 := by
  intro D
  obtain ⟨hm,hi⟩ := transfer h u hr (measurable_const (a:=(1:ℝ≥0∞)))
  have he : (∫⁻ ω, (1:ℝ≥0∞) ∂P) = 1 := by simp
  rw [he] at hi
  rw [← ENNReal.toReal_one]
  refine real_count (g:=fun ω => (D ω).ncard) hm hi ENNReal.one_ne_top ?_
  filter_upwards [finite_interval h u hr] with ω hf
  simp only [D,comp_apply,received,mass_of_count,← hf.1.cast_ncard_eq,ENat.toENNReal_coe]

/-- E:jar-ancestors. Count just the sites whose j-translate leaves
the interval, using the same parent field at both terminals. -/
lemma capped (h : Clocks P N) (u : ℝ) (hr : r ≤ t) (j : ℕ) :
    let D := anchorDescendants u r t ∘ N
    let Z := anchorAncestor u r t ∘ N
    Integrable (fun ω => ((min (D ω).ncard j : ℕ) : ℝ)) P ∧
      (∫ ω, ((min (D ω).ncard j : ℕ) : ℝ) ∂P) = P.real {ω | Z ω 0 ≠ Z ω j} := by
  intro D Z
  let E := {n | origin u r t n 0 ≠ origin u r t n j}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (origin_meas u r t).eval (origin_meas u r t).eval).compl
  let U := E.indicator fun _ => (1:ℝ≥0∞)
  obtain ⟨hm,hi⟩ := transfer h u hr (show Measurable U from measurable_const.indicator hE)
  have he : (∫⁻ ω, U (N ω) ∂P) = P {ω | Z ω 0 ≠ Z ω j} := by
    calc
      _ = P (N ⁻¹' E) := by
        rw [← lintegral_indicator_one (h.1 hE)]
        exact lintegral_congr fun ω => by simp [U,indicator]
      _ = _ := by
        apply measure_congr
        filter_upwards [(depth_and_good h).2] with ω hn
        simp only [E,Z,comp_apply,mem_preimage,mem_ofPred_eq,origin_eq hn]
  rw [he] at hi
  refine real_count (g:=fun ω => min (D ω).ncard j) hm hi (measure_ne_top _ _) ?_
  filter_upwards [(depth_and_good h).2,finite_interval h u hr] with ω hn hf
  have hD : (D ω).Finite ∧ OrdConnected (D ω) := hf
  have hB := hD.1.subset (show markedEdge (D ω) j ⊆ D ω from fun _ h => h.1)
  have hb : received u r t U (N ω) = (markedEdge (D ω) j).encard.toENNReal := by
    rw [← mass_of_count]
    apply tsum_congr
    intro i
    change (D ω).indicator (fun k => U (shift k (N ω))) i = _
    by_cases hy : i ∈ D ω
    · have hz : anchorAncestor u r t (N ω) i = 0 := hy
      rw [indicator_of_mem hy]
      have iff : i ∈ markedEdge (D ω) j ↔ anchorAncestor u r t (N ω) (j+i) ≠ 0 := by
        simp only [markedEdge,mem_ofPred_eq,hy,true_and]
        rw [add_comm]
        rfl
      simp only [U,E,indicator,mem_ofPred_eq,origin_shift hn u hr,zero_add,hz,iff]
      split_ifs <;> first | rfl | exfalso; omega
    · rw [indicator_of_notMem hy, indicator_of_notMem (show i ∉ markedEdge (D ω) j from
        fun h => hy h.1)]
  rw [comp_apply,hb,← hB.cast_ncard_eq,markedEdge_size hD.1 hD.2,ENat.toENNReal_coe]

end TetrominoDeposition.Sh.Meeting

namespace TetrominoDeposition.Sh

open Graphical

theorem anchorDescendantMass.{u} : AnchorDescendantMass.{u} := by
  intro Ω _ P _ N h
  refine ⟨Meeting.shifted h, ?_⟩
  intro u r t hr Z D
  obtain ⟨hm,hi⟩ := Meeting.mean_one h u hr
  exact ⟨Meeting.ancestor_meas h u r t, Meeting.finite_interval h u hr,
    fun _ hU => (Meeting.transfer h u hr hU).2, hm, hi, Meeting.capped h u hr⟩

theorem anchorL1.{u} : AnchorL1.{u} := ⟨anchorParentSelection, anchorDescendantMass⟩

end TetrominoDeposition.Sh
