/-
Le Chen. The mass of the good exteriors: the section probability of the merged field
integrates to the probability of the event. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Exterior.MergeLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.Exterior

open Graphical Confined Lift FourCover FourSites Crossing

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits}

/-- If the event reads the ring on (s,t] and has probability at least p,
the exteriors whose section probability is at least p/2 form a measurable
set of mass at least p/2. -/
theorem good_mass (hm : MarkedClocks α P N K) (L : ℕ) (s t : Time)
    (E : Set (Cell.Observation → ℕ)) (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (hG : p ≤ P.real {ω | ringData L univ s t (Cell.fieldOf (N ω) (K ω)) ∈ E}) :
    p / 2 ≤ P.real {ω' | p / 2 ≤ P.real {ω | ringData L univ s t
        (merge L (Cell.fieldOf (N ω') (K ω')) (Cell.fieldOf (N ω) (K ω))) ∈ E}} ∧
    MeasurableSet {ω' | p / 2 ≤ P.real {ω | ringData L univ s t
        (merge L (Cell.fieldOf (N ω') (K ω')) (Cell.fieldOf (N ω) (K ω))) ∈ E}} := by
  classical
  have hX : Measurable fun ω => Cell.fieldOf (N ω) (K ω) := (Cell.freshRegions α Ω P N K hm).1
  set F := fun q : Ω × Ω => ringData L univ s t
    (merge L (Cell.fieldOf (N q.1) (K q.1)) (Cell.fieldOf (N q.2) (K q.2))) with hFdef
  have hF : Measurable F :=
    (ringData_meas L univ s t).comp ((merge_meas L).comp ((hX.comp measurable_fst).prodMk
      (hX.comp measurable_snd)))
  set S := F ⁻¹' E with hSdef
  have hS : MeasurableSet S := hF hE
  set g : Ω → ENNReal := fun ω' => P (Prod.mk ω' ⁻¹' S) with hgdef
  have hg : Measurable g := measurable_measure_prodMk_left hS
  have hsec : ∀ ω', P.real {ω | ringData L univ s t
      (merge L (Cell.fieldOf (N ω') (K ω')) (Cell.fieldOf (N ω) (K ω))) ∈ E} = (g ω').toReal :=
    fun ω' => rfl
  simp only [hsec]
  set A := {ω' | p / 2 ≤ (g ω').toReal} with hAdef
  have hA : MeasurableSet A := measurableSet_le measurable_const hg.ennreal_toReal
  refine ⟨?_, hA⟩
  -- the integral of the section probability
  have hint : (P.prod P) S = P {ω | ringData L univ s t (Cell.fieldOf (N ω) (K ω)) ∈ E} := by
    have h1 : (P.prod P) S = (Measure.map F (P.prod P)) E := (Measure.map_apply hF hE).symm
    rw [h1, hFdef, merge_law hm L s t,
      Measure.map_apply (f := fun ω => ringData L univ s t (Cell.fieldOf (N ω) (K ω)))
        ((ringData_meas L univ s t).comp hX) hE]
    rfl
  have hlin : (P.prod P) S = ∫⁻ ω', g ω' ∂P := Measure.prod_apply hS
  have hpt : ∀ ω', g ω' ≤ A.indicator 1 ω' + ENNReal.ofReal (p / 2) := by
    intro ω'
    by_cases hω : ω' ∈ A
    · rw [indicator_of_mem hω, Pi.one_apply]
      exact (prob_le_one).trans le_self_add
    · rw [indicator_of_notMem hω, zero_add]
      have hlt : (g ω').toReal < p / 2 := lt_of_not_ge hω
      calc g ω' = ENNReal.ofReal (g ω').toReal := (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal (p / 2) := ENNReal.ofReal_le_ofReal hlt.le
  have hbound : ∫⁻ ω', g ω' ∂P ≤ P A + ENNReal.ofReal (p / 2) := by
    calc ∫⁻ ω', g ω' ∂P ≤ ∫⁻ ω', (A.indicator 1 ω' + ENNReal.ofReal (p / 2)) ∂P :=
          lintegral_mono hpt
      _ = P A + ENNReal.ofReal (p / 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hA,
            lintegral_const, measure_univ, mul_one]
  have hlow : ENNReal.ofReal p ≤ P A + ENNReal.ofReal (p / 2) := by
    refine le_trans ?_ (hint ▸ hlin ▸ hbound)
    exact ENNReal.ofReal_le_of_le_toReal hG
  have hfin : P A + ENNReal.ofReal (p / 2) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, ENNReal.ofReal_ne_top⟩
  have := ENNReal.toReal_mono hfin hlow
  rw [ENNReal.toReal_ofReal hp, ENNReal.toReal_add (measure_ne_top P A) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)] at this
  rw [measureReal_def]
  linarith

end TetrominoDeposition.Ring.Exterior
