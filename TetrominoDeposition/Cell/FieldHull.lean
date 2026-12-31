/-
Le Chen. A property of the clocks, bounded on every clock space, is covered by one measurable
set of fields with the same bound. Used for the exclusions of one slab, Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FilmModel
public import TetrominoDeposition.Cell.PriorityExtend
public import TetrominoDeposition.Cell.SiteMarks
public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical Chord Competition

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Almost surely every site launches infinitely often. -/
lemma counts_unbounded (h : MarkedClocks α P N B) :
    ∀ᵐ ω ∂P, ∀ (i : ℤ) (k : ℕ), ∃ m : ℕ, k < N ω i m := by
  obtain ⟨-,-,-,-,hl⟩ := h.1
  have hall : ∀ᵐ ω ∂P, ∀ (i : ℤ) (s : ℕ), ∃ m : ℕ, N ω i s < N ω i m := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    refine ge_of_tendsto (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))) (Eventually.of_forall fun m => ?_)
    have hs : (s : Time) ≤ ((s + m : ℕ) : Time) := by exact_mod_cast Nat.le_add_right s m
    have hz := (hl i s _ hs).measureReal_eq (p := fun k => k = 0) (measurableSet_singleton (0:ℕ))
    change P.real {ω | N ω i (s + m : ℕ) - N ω i s = 0} =
      (poissonMeasure (((s + m : ℕ) : Time) - s)).real {0} at hz
    simp only [Nat.cast_add, add_tsub_cancel_left, poissonMeasure_real_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, NNReal.coe_natCast] at hz
    refine le_trans (measureReal_mono ?_) hz.le
    intro ω hω
    exact Nat.sub_eq_zero_of_le
      (le_of_not_gt fun e => hω ⟨s+m,by simpa only [Nat.cast_add] using e⟩)
  filter_upwards [hall] with ω hw i k
  induction k with
  | zero =>
    obtain ⟨t,ht⟩ := hw i 0
    exact ⟨t,lt_of_le_of_lt (Nat.zero_le _) ht⟩
  | succ k ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := hw i s
    exact ⟨t,lt_of_le_of_lt (Nat.succ_le_of_lt hs) ht⟩

theorem field_hull (h : MarkedClocks α P N B) {Bad : Counts → Bits → Prop} {e : ℝ≥0∞}
    (hb : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts) (B' : Ω' → Bits), MarkedClocks α P' N' B' →
        P' {ω | Bad (N' ω) (B' ω)} ≤ e) :
    ∃ T : Set ClockField, MeasurableSet T ∧ P {ω | clocksOf N B ω ∈ T} ≤ e ∧
      ∀ x, SitePaths x → Bad (countsOf x) (markOf x) → x ∈ T := by
  obtain ⟨ρ,_,hρ,f,hf,hfe⟩ := build_model h
  let E : Set Film := {g | Bad (frames g) (flags g)}
  have hE : ρ E ≤ e := by
    let q : ULift.{u} Film ≃ᵐ Film := MeasurableEquiv.ulift
    let Q := ρ.map q.symm
    have hq : MeasurePreserving q Q ρ := q.symm.measurePreserving_symm ρ
    have : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff q.symm.measurable.aemeasurable).2 inferInstance
    have g := hb (ULift.{u} Film) Q _ _ (pull_marked hρ hq)
    change Q (q ⁻¹' E) ≤ e at g
    rw [show Q (q ⁻¹' E) = ρ E by
      change ρ.map q.symm _ = _
      rw [q.symm.map_apply]; rfl] at g
    exact g
  obtain ⟨D,hD,hDE⟩ := film_set (measurableSet_toMeasurable ρ E)
  let d : ClockField → Catalogue := fun x => (countsOf x,marks (markOf x))
  have hd : Measurable d := countsOf_meas.prodMk (marks_meas.comp markOf_meas)
  refine ⟨d ⁻¹' D,hd hD,?_,fun x hx hB => ?_⟩
  · have e₁ : {ω | clocksOf N B ω ∈ d ⁻¹' D} ≤ᵐ[P] f ⁻¹' toMeasurable ρ E := by
      filter_upwards [hfe,regular_ae h.1,counts_unbounded h] with ω h₁ h₂ h₃ hω
      have e₂ : d (clocksOf N B ω) = tape (f ω) := by
        rw [h₁]
        refine Prod.ext (countsOf_field h₂ _) ?_
        change marks (markOf (fieldOf (N ω) (B ω))) = _
        congr 1
        funext ⟨i,k⟩
        obtain ⟨m,hm⟩ := h₃ i k
        exact markOf_field h₂ _ hm
      change f ω ∈ toMeasurable ρ E
      rw [← hDE]
      change tape (f ω) ∈ D
      rw [← e₂]; exact hω
    refine (measure_mono_ae e₁).trans ?_
    rw [hf.measure_preimage (measurableSet_toMeasurable ρ E).nullMeasurableSet,
      measure_toMeasurable]
    exact hE
  · let g : Film := ⟨d x,fun i => ⟨by
        change x (i,true) 0 + x (i,false) 0 = 0
        rw [(hx _).1, (hx _).1],counts_mono hx i,
      (hx (i,true)).2.2.add (hx (i,false)).2.2⟩,fun _ => rfl⟩
    have hg : g ∈ E := hB
    have := subset_toMeasurable ρ E hg
    rw [← hDE] at this
    exact this

end TetrominoDeposition.Cell
