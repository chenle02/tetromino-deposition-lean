/-
Le Chen. The middle and fresh samples of the doubling argument. Book, Chapter 16 (in the proof
of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.SampleSupplyTarget
public import TetrominoDeposition.Endgame.LocalSupplyClosure
public import TetrominoDeposition.Endgame.TripleFirstReader
public import TetrominoDeposition.Endgame.TripleReaderClosure
public import TetrominoDeposition.Endgame.TripleMiddleClosure
public import TetrominoDeposition.Endgame.TripleLocalClosure
public import TetrominoDeposition.Endgame.TripleEndpointsClosure
public import TetrominoDeposition.Endgame.TripleRestrictionClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

namespace Triple.Samples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {D : LocalData Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν]
  {g : ℕ → Counts × Marks → Offers.Row}

lemma first_meas (hM : MarkedClocks α P D.N D.A) (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (firstRow g D n) := (hg n).comp (AtCut.input_meas hM)

lemma fresh_meas (hM : MarkedClocks α P D.N D.A) (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (localFresh D (firstRow g D n) n) :=
  ((first_meas hM hg n).comp measurable_fst).prodMk
    (measurable_snd.prodMk (AtCut.gain_meas hM n 0))

omit [IsProbabilityMeasure P] in
lemma next_meas (hM : MarkedClocks α P D.N D.A) (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (localMiddle D (nextRow g D n) n) :=
  AtCut.middle_meas hM (AtCut.row_meas hM n (hg n)) n

/-- The walk keeps its law in the middle sample. -/
lemma middle_walk (hM : MarkedClocks α P D.N D.A) (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    (middleSample g P D ν n).map (fun s => s.2.1) = ν := by
  rw [middleSample, Measure.map_map (by fun_prop) (next_meas hM hg n)]
  change (P.prod ν).map Prod.snd = ν
  exact measurePreserving_snd.map_eq

/-- The fresh walk is independent of the row on the same clocks. -/
lemma fresh_split (hM : MarkedClocks α P D.N D.A) (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    (freshSample g P D ν n).map (fun s => (s.1, s.2.1)) =
      (P.map (firstRow g D n)).prod ν := by
  rw [freshSample, Measure.map_map (by fun_prop) (fresh_meas hM hg n)]
  change (P.prod ν).map (Prod.map (firstRow g D n) id) = _
  rw [← Measure.map_prod_map P ν (first_meas hM hg n) measurable_id, Measure.map_id]

omit [IsProbabilityMeasure ν] in
/-- The walk and the gain at zero have the same law in both samples. -/
lemma same_age (hM : MarkedClocks α P D.N D.A) (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    (freshSample g P D ν n).map (fun s => (s.2.1, s.2.2)) =
      (middleSample g P D ν n).map (fun s => (s.2.1, s.2.2.1 0)) := by
  rw [freshSample, middleSample, Measure.map_map (by fun_prop) (fresh_meas hM hg n),
    Measure.map_map (by fun_prop) (next_meas hM hg n)]
  rfl

end Triple.Samples

open Triple.Samples

theorem sampleSupply : SampleSupply.{u} := by
  intro α hα v B hv hB hT
  obtain ⟨hex, hall⟩ := tripleReader.{u} (v 0)
  refine ⟨hex, fun g hg Ω _ P _ N M hM d ν _ hw => ?_⟩
  intro D ρ out S F
  obtain ⟨-, ⟨A, hA, hS⟩, -, -, -, hL⟩ := localSupply.{u} α hα v B hv hB hT Ω P N M hM
  have hl : LocalBounds P D ν := hL d ν hw
  have hR := hall g hg α Ω P D ν rfl hM hw.1
  have hJ := fun n => tripleMiddle.{u} α Ω P D ν hM hw.1 n (g n) (hg.1 n)
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ D.B n := hS.mono fun _ h => h.1
  have : ∀ n, IsProbabilityMeasure (S n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (next_meas hM hg.1 n).aemeasurable).mpr inferInstance
  have : ∀ n, IsProbabilityMeasure (F n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (fresh_meas hM hg.1 n).aemeasurable).mpr inferInstance
  refine ⟨fun n => ⟨(hJ n).1, (hJ n).2.1,
    (Triple.FirstInterval.pinned_meas hM n).aemeasurable, (next_meas hM hg.1 n).aemeasurable,
    (fresh_meas hM hg.1 n).aemeasurable,
    ⟨middle_walk hM hg.1 n, (hJ n).2.2, fresh_split hM hg.1 n⟩, fun r => (hR.1 n r).1⟩, ?_⟩
  intro ε hε r ω ω'
  let Λ := fun n => (P.prod ν).map (Triple.localFar D (Triple.nextRow g D n) n (r n))
  have hG : Triple.Gains ω ω' D.B :=
    (tripleLocal.{u} D.B ε hε h1 Ω P D ν (Triple.nextRow g D) S F Λ rfl hl
      (Filter.Eventually.of_forall fun n => ⟨(hJ n).2.1.aemeasurable, rfl, rfl,
        same_age hM hg.1 n⟩)).1
  have hE : Triple.Endpoints ω ω' r :=
    tripleEndpoints d r ν S F hw (Filter.Eventually.of_forall fun n =>
      ⟨middle_walk hM hg.1 n, by
        have h := congrArg (Measure.map Prod.snd) (fresh_split (D := D) (ν := ν) hM hg.1 n)
        rw [Measure.map_map measurable_snd (by fun_prop)] at h
        have := (hJ n).1.isProbabilityMeasure_iff.mpr inferInstance
        exact h.trans measurePreserving_snd.map_eq⟩)
  have hQ : Triple.RapidLosses ω ω' := hR.2 ε hε h1 hl
  exact ⟨hG, hE, hQ, (tripleRestriction D.B ε hε ⟨A, hA, hS.mono fun _ h => ⟨h.1, h.2.2.2⟩⟩
    (hS.mono fun _ h => h.2.1) S F hG hE hQ).1⟩

end TetrominoDeposition.Endgame
