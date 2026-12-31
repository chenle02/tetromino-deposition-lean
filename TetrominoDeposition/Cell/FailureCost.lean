/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.InsertWitness

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

/-- Failure measured by outer probability, allowing predicates that
quantify over all times. -/
def WithinCost (P : Measure Ω) (e : ℝ) (U : Ω → Prop) :=
  P.real {ω | ¬ U ω} ≤ e

variable {F G : Ω → Prop}

omit [IsProbabilityMeasure P] in
lemma WithinCost.relax (h : WithinCost P e F) (he : e ≤ c) : WithinCost P c F :=
  le_trans h he

lemma WithinCost.mp (h : WithinCost P e F) (hg : ∀ᵐ ω ∂P, F ω → G ω) :
    WithinCost P e G :=
  (real_event_le (hg.mono fun _ hw => mt hw)).trans h

lemma WithinCost.both (h : WithinCost P e F) (hg : WithinCost P c G) :
    WithinCost P (e+c) (fun ω => F ω ∧ G ω) := by
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add h hg))
  exact fun _ hω => not_and_or.mp hω

omit [IsProbabilityMeasure Q] in
lemma WithinCost.pull (h : WithinCost P e F) {u : S → Ω} (hu : MeasurePreserving u Q P) :
    WithinCost Q e (fun ω => F (u ω)) :=
  (ENNReal.toReal_mono (measure_ne_top _ _) (hu.measure_preimage_le {ω | ¬F ω})).trans h

omit [IsProbabilityMeasure P] in
lemma within_ae (he : 0 ≤ e) (hf : ∀ᵐ ω ∂P, F ω) : WithinCost P e F := by
  unfold WithinCost
  rw [measureReal_def,ae_iff.mp hf,ENNReal.toReal_zero]
  exact he

omit [IsProbabilityMeasure P] in
lemma within_score {X Y : Ω → ℝ} :
    WithinCost P e (fun ω => X ω ≤ Y ω) ↔ P.real {ω | Y ω < X ω} ≤ e := by
  simp only [WithinCost,not_le]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma within_back {F : Ω → Prop} {u : S → Ω} (hm : NullMeasurableSet {ω | ¬ F ω} P)
    (hu : MeasurePreserving u Q P) (h : WithinCost Q e (fun ω => F (u ω))) :
    WithinCost P e F := by
  unfold WithinCost
  rw [← hu.measureReal_preimage hm]
  exact h

end Chord

end TetrominoDeposition.Cell
