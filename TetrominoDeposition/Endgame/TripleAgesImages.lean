/-
Le Chen. Read the first gain jointly with the walk and retain the fresh row. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleAgesTarget
public import TetrominoDeposition.Endgame.TripleLocalSamples

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Physical

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω}
  {ν : Gaussian.Law} {row a : ℕ → Ω → Offers.Row} {ρ : ℕ → Measure Offers.Row}
  {M : ℕ → Measure MiddleSample} {F : ℕ → Measure FreshSample}

/-- Compose an observation known only up to null sets with a measurable read. -/
lemma project_law {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : Ω → X} {σ : Measure X} (h : HasLaw f σ P) {p : X → Y} (hp : Measurable p) :
    HasLaw (fun w => p (f w)) (σ.map p) P :=
  HasLaw.fun_comp (show HasLaw p (σ.map p) σ from ⟨hp.aemeasurable, rfl⟩) h

/-- At age m, the gain and the input walk in the same product experiment. -/
lemma physical_age {m : ℕ}
    (hm : HasLaw (localMiddle data (row m) m) (M m) (P.prod ν)) :
    HasLaw (fun w => (w.2, data.gain m 0 w)) (ageLaw M m) (P.prod ν) :=
  project_law hm (p := fun s => (s.2.1, s.2.2.1 0))
    (measurable_snd.fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd.fst))

/-- Only the row changes in the fresh realization of the age-n pair.
Its law on the clock space includes measurability up to null sets. -/
lemma fresh_law [IsProbabilityMeasure ν]
    (hm : ∀ᶠ n : ℕ in atTop, HasLaw (localMiddle data (row n) n) (M n) (P.prod ν))
    (h : ∀ᶠ n : ℕ in atTop, HasLaw (a n) (ρ n) P ∧
      (P.prod ν).map (localFresh data (a n) n) = F n) :
    ∀ᶠ n : ℕ in atTop, HasLaw (localFresh data (a n) n) (F n) (P.prod ν) := by
  filter_upwards [hm, h] with n hm h
  have ha : AEMeasurable (a n) ((P.prod ν).map Prod.fst) := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact h.1.aemeasurable
  exact ⟨(ha.comp_aemeasurable measurable_fst.aemeasurable).prodMk
    (physical_age hm).aemeasurable, h.2⟩

end TetrominoDeposition.Endgame.Triple.Physical
