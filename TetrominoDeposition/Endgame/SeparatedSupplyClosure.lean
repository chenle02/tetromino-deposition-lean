/-
Le Chen. The separated increments and the two ages of the doubling argument. Book, Chapter 16
(in the proof of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.SeparatedSupplyTarget
public import TetrominoDeposition.Endgame.SampleSupplyClosure
public import TetrominoDeposition.Endgame.TripleAgesClosure
public import TetrominoDeposition.Endgame.TripleSeparatedClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell Triple.Samples

universe u

/-- The covariance of the age law, at every age and radius. -/
lemma Triple.Samples.age_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {D : LocalData Ω} {ν : Gaussian.Law}
    [IsProbabilityMeasure ν] {g : ℕ → Counts × Marks → Offers.Row}
    (hM : MarkedClocks α P D.N D.A) (hg : ∀ n, Measurable (g n)) (m r : ℕ) :
    Triple.ageCov (Triple.ageLaw (Triple.middleSample g P D ν)) m r =
      covariance (D.gain m 0) (fun w => (w.2 r - w.2 (-(r : ℤ))) ^ 2) (P.prod ν) := by
  have eval (i : ℤ) : Measurable (fun s : Triple.AgeSample => s.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h : HasLaw (Triple.localMiddle D (Triple.nextRow g D m) m)
      (Triple.middleSample g P D ν m) (P.prod ν) := ⟨(next_meas hM hg m).aemeasurable, rfl⟩
  exact ((Triple.Physical.physical_age h).covariance_comp (f := Prod.snd)
    (g := fun s => (s.1 r - s.1 (-(r : ℤ))) ^ 2) measurable_snd.aemeasurable
    (((eval r).sub (eval (-(r : ℤ)))).pow_const (2 : ℕ)).aemeasurable).symm

theorem separatedSupply : SeparatedSupply.{u} := by
  intro α hα v B hv hB hT g hg Ω _ P _ N M hM d ν _ hw
  intro D S F κ
  obtain ⟨-, ⟨A, hA, hS⟩, -, -, -, hL⟩ := localSupply.{u} α hα v B hv hB hT Ω P N M hM
  have hl : LocalBounds P D ν := hL d ν hw
  have hJ := fun n => tripleMiddle.{u} α Ω P D ν hM hw.1 n (g n) (hg.1 n)
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ D.B n := hS.mono fun _ h => h.1
  have : ∀ n, IsProbabilityMeasure (S n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (next_meas hM hg.1 n).aemeasurable).mpr inferInstance
  have : ∀ n, IsProbabilityMeasure (F n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (fresh_meas hM hg.1 n).aemeasurable).mpr inferInstance
  have : ∀ n, IsProbabilityMeasure (P.map (Triple.firstRow g D n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hJ n).1.aemeasurable).mpr inferInstance
  have hr : ∀ n, AEMeasurable (Triple.nextRow g D n) P := fun n => (hJ n).2.1.aemeasurable
  obtain ⟨hκ, hages, -, -⟩ := tripleAges.{u} Ω P D ν (Triple.nextRow g D)
    (Triple.firstRow g D) (fun n => P.map (Triple.firstRow g D n)) S F hl
    (Filter.Eventually.of_forall fun n => ⟨hr n, (hJ n).1, rfl, rfl⟩)
  refine ⟨hκ, hages, age_cov (D := D) hM hg.1, ?_⟩
  intro ε hε r Λ
  have hm : ∀ n, AEMeasurable (Triple.localFar D (Triple.nextRow g D n) n (r n)) (P.prod ν) :=
    fun n => (Triple.Separation.sample_law hM ν (hr n) n (r n)).aemeasurable
  have : ∀ n, IsProbabilityMeasure (Λ n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hm n)).mpr inferInstance
  exact ⟨hm, (tripleLocal.{u} D.B ε hε h1 Ω P D ν (Triple.nextRow g D) S F Λ rfl hl
      (Filter.Eventually.of_forall fun n => ⟨hr n, rfl, rfl, same_age hM hg.1 n⟩)).2,
    (tripleSeparated.{u} D.B ε d hε h1 α Ω P D ν (Triple.nextRow g D) rfl hM hw hl
      (Filter.Eventually.of_forall hr)).1⟩

end TetrominoDeposition.Endgame
