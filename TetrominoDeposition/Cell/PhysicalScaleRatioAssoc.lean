/-
Le Chen. Positive association of the shortfall and interval upper-path good events on (0, t]
via route lift and Cell.same_direction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioProduct
public import TetrominoDeposition.Ages.InsertRoute
public import TetrominoDeposition.Ages.KernelReader
public import TetrominoDeposition.Cell.EitherPair
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

lemma wordWeights_eq_weightsAt (n : Counts) (b : Bits) (hn : regular n)
    (t : Time) (x y : ℤ) :
    TetrominoDeposition.Ages.Diagram.wordWeights t (fieldOf n b) x y =
      weightsAt n (marks b) 0 t x y := by
  ext q
  constructor
  · rintro ⟨cs', hw⟩
    exact ⟨cs', by
      have h := (TetrominoDeposition.Ages.Diagram.Confined.word_iff hn
        (TetrominoDeposition.Ages.Insert.tracks_field hn b t _)
        (TetrominoDeposition.Ages.Diagram.confined_sum cs' y) Subset.rfl
        (moved_closed 0 0 t)).mp hw
      simpa using h⟩
  · rintro ⟨cs', hr⟩
    exact ⟨cs', by
      apply (TetrominoDeposition.Ages.Diagram.Confined.word_iff hn
        (TetrominoDeposition.Ages.Insert.tracks_field hn b t _)
        (TetrominoDeposition.Ages.Diagram.confined_sum cs' y) Subset.rfl
        (moved_closed 0 0 t)).mpr
      simpa using hr⟩

/-- Good shortfall field set on (0, t]. -/
def fieldShortGood (v B δ η A : ℝ) (t : Time) : Set ClockField :=
  {F | ∀ x y q : ℤ, |(y : ℝ)| ≤ A * B ^ 2 →
    q ∈ TetrominoDeposition.Ages.Diagram.wordWeights t F x y →
    (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B}

/-- Good upper path field set on (0, t]. -/
def fieldUpperGood (v B Mp eps k : ℝ) (t : Time) : Set ClockField :=
  {F | ∀ x y q : ℤ,
    q ∈ TetrominoDeposition.Ages.Diagram.wordWeights t F x y →
    (q : ℝ) - (t : ℝ) * v ≤
      Mp * B + eps * |(y : ℝ)| / (k * B) - |(x : ℝ) - y| / (2 * B)}

lemma measurableSet_fieldShortGood (v B δ η A : ℝ) (t : Time) :
    MeasurableSet (fieldShortGood v B δ η A t) := by
  apply test_forall; intro x
  apply test_forall; intro y
  apply test_forall; intro q
  apply test_imp
  · exact test_const _
  · apply test_imp
    · exact TetrominoDeposition.Ages.Diagram.wordWeights_meas t x y q
    · exact test_const _

lemma measurableSet_fieldUpperGood (v B Mp eps k : ℝ) (t : Time) :
    MeasurableSet (fieldUpperGood v B Mp eps k t) := by
  apply test_forall; intro x
  apply test_forall; intro y
  apply test_forall; intro q
  apply test_imp
  · exact TetrominoDeposition.Ages.Diagram.wordWeights_meas t x y q
  · exact test_const _

lemma fieldShortGood_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (v B δ η A : ℝ) (t : Time) :
    MonotoneByInsertion P α (clocksOf N M) false (fieldShortGood v B δ η A t) := by
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t0 (ht0 : (0 : ℝ) < t0)
  have hu : (0 : Time) < t0.toNNReal := Real.toNNReal_pos.mpr ht0
  filter_upwards [regular_ae hM.1, ae_all_iff.mpr fun i => quiet_at hM.1 i t0.toNNReal] with ω hn hq
  intro hD x y q hy hq_mem
  simp only [clocksOf, fieldShortGood] at hD
  simp only [clocksOf] at hq_mem
  rw [wordWeights_eq_weightsAt (N ω) (M ω) hn t x y] at hq_mem
  obtain ⟨cs, hr⟩ := hq_mem
  obtain ⟨cs', q', hqq, hr'⟩ :=
    TetrominoDeposition.Ages.Insert.lift_window (z := pt.1) hn hu hq pt.2 (M ω) hr
  have hmem' : q' ∈ TetrominoDeposition.Ages.Diagram.wordWeights t
      (insertAt pt t0.toNNReal (fieldOf (N ω) (M ω))) x y := by
    refine ⟨cs', ?_⟩
    apply (TetrominoDeposition.Ages.Diagram.Confined.word_iff
      (TetrominoDeposition.Ages.Insert.regular_add hn hu hq)
      (TetrominoDeposition.Ages.Insert.tracks_add hn hu hq pt.2 (M ω) t _)
      (TetrominoDeposition.Ages.Diagram.confined_sum cs' y) Subset.rfl
      (moved_closed 0 0 t)).mpr
    simpa using hr'
  have hbound' := hD x y q' hy hmem'
  have hqqR : (q : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hqq
  linarith

lemma fieldUpperGood_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (v B Mp eps k : ℝ) (t : Time) :
    MonotoneByInsertion P α (clocksOf N M) false (fieldUpperGood v B Mp eps k t) := by
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t0 (ht0 : (0 : ℝ) < t0)
  have hu : (0 : Time) < t0.toNNReal := Real.toNNReal_pos.mpr ht0
  filter_upwards [regular_ae hM.1, ae_all_iff.mpr fun i => quiet_at hM.1 i t0.toNNReal] with ω hn hq
  intro hD x y q hq_mem
  simp only [clocksOf, fieldUpperGood] at hD
  simp only [clocksOf] at hq_mem
  rw [wordWeights_eq_weightsAt (N ω) (M ω) hn t x y] at hq_mem
  obtain ⟨cs, hr⟩ := hq_mem
  obtain ⟨cs', q', hqq, hr'⟩ :=
    TetrominoDeposition.Ages.Insert.lift_window (z := pt.1) hn hu hq pt.2 (M ω) hr
  have hmem' : q' ∈ TetrominoDeposition.Ages.Diagram.wordWeights t
      (insertAt pt t0.toNNReal (fieldOf (N ω) (M ω))) x y := by
    refine ⟨cs', ?_⟩
    apply (TetrominoDeposition.Ages.Diagram.Confined.word_iff
      (TetrominoDeposition.Ages.Insert.regular_add hn hu hq)
      (TetrominoDeposition.Ages.Insert.tracks_add hn hu hq pt.2 (M ω) t _)
      (TetrominoDeposition.Ages.Diagram.confined_sum cs' y) Subset.rfl
      (moved_closed 0 0 t)).mpr
    simpa using hr'
  have hbound' := hD x y q' hmem'
  have hqqR : (q : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hqq
  linarith

lemma short_up_assoc_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (v0 B δ η A Mp eps k : ℝ) (t : Time) :
    P.real (shortfallGoodSet N M v0 B δ η t A) *
      P.real {ω : Ω | upperPathBound (N ω) (marks (M ω)) v0 B Mp eps k 0 t} ≤
    P.real (shortfallGoodSet N M v0 B δ η t A ∩
      {ω : Ω | upperPathBound (N ω) (marks (M ω)) v0 B Mp eps k 0 t}) := by
  have hassoc := same_direction hM (measurableSet_fieldShortGood v0 B δ η A t)
    (measurableSet_fieldUpperGood v0 B Mp eps k t) (up := false)
    (fieldShortGood_mono hM v0 B δ η A t) (fieldUpperGood_mono hM v0 B Mp eps k t)
  dsimp only at hassoc
  have hS_ae : (clocksOf N M) ⁻¹' fieldShortGood v0 B δ η A t =ᵐ[P]
      shortfallGoodSet N M v0 B δ η t A := by
    filter_upwards [regular_ae hM.1] with ω hn
    simp only [Set.mem_preimage, clocksOf]
    constructor
    · intro h x y q hy hq
      apply h x y q hy
      rw [wordWeights_eq_weightsAt (N ω) (M ω) hn t x y]
      exact hq
    · intro h x y q hy hq
      apply h x y q hy
      rw [wordWeights_eq_weightsAt (N ω) (M ω) hn t x y] at hq
      exact hq
  have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
  have hC_ae : (clocksOf N M) ⁻¹' fieldUpperGood v0 B Mp eps k t =ᵐ[P]
      {ω : Ω | upperPathBound (N ω) (marks (M ω)) v0 B Mp eps k 0 t} := by
    filter_upwards [regular_ae hM.1] with ω hn
    simp only [Set.mem_preimage, clocksOf]
    constructor
    · intro h x y q hq
      have h' := h x y q
        (by rw [wordWeights_eq_weightsAt (N ω) (M ω) hn t x y]; exact hq)
      change (q : ℝ) - ((t : ℝ) - ((0 : Time) : ℝ)) * v0 ≤ _
      rw [hzero, sub_zero]
      exact h'
    · intro h x y q hq
      have h' := h x y q
      rw [wordWeights_eq_weightsAt (N ω) (M ω) hn t x y] at hq
      have h' := h x y q hq
      change (q : ℝ) - ((t : ℝ) - ((0 : Time) : ℝ)) * v0 ≤ _ at h'
      rw [hzero, sub_zero] at h'
      exact h'
  have hPS := measureReal_congr hS_ae
  have hPU := measureReal_congr hC_ae
  have hPI := measureReal_congr
    (show (clocksOf N M) ⁻¹' (fieldShortGood v0 B δ η A t ∩
        fieldUpperGood v0 B Mp eps k t) =ᵐ[P]
        (shortfallGoodSet N M v0 B δ η t A ∩
          {ω : Ω | upperPathBound (N ω) (marks (M ω)) v0 B Mp eps k 0 t}) from by
      rw [Set.preimage_inter]
      filter_upwards [hS_ae, hC_ae] with ω h1 h2
      exact and_congr h1 h2)
  rw [hPS, hPU] at hassoc
  rw [← hPI]
  exact hassoc

end PhysicalScaleRatio

end TetrominoDeposition.Cell
