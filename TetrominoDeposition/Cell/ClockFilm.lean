/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ResampleAndTranslateTarget
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.CombineLaws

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

/-- The coordinate sigma algebra alone cannot test continuity at every
time. Keep that property on the sample space itself. -/
def filmSpace : Set Catalogue :=
  {f | (∀ i, f.1 i 0 = 0 ∧ Monotone (f.1 i) ∧ IsCadlag (f.1 i)) ∧
    ∀ p, f.2 p = cell (f.2 p).2}

abbrev Film := ↥filmSpace

def frames (f : Film) : Counts := f.val.1
def flags (f : Film) : Bits := fun p => (f.val.2 p).2
abbrev tape (f : Film) := f.val

lemma tape_meas : Measurable tape := measurable_subtypeVal

lemma frames_meas : Measurable frames := tape_meas.fst

lemma flags_meas : Measurable flags := Measurable.of_eval fun _ => tape_meas.snd.eval.snd

lemma tape_eq (f : Film) : tape f = (frames f,marks (flags f)) :=
  Prod.ext rfl (funext f.property.2)

lemma record_tape : recordOf frames (marks ∘ flags) = tape :=
  funext fun f => (tape_eq f).symm

lemma film_set {E : Set Film} (he : MeasurableSet E) :
    ∃ D : Set Catalogue, MeasurableSet D ∧ tape ⁻¹' D = E :=
  MeasurableSpace.measurableSet_comap.mp he

lemma tape_inj {μ ρ : Measure Film} (he : μ.map tape = ρ.map tape) : μ = ρ := by
  ext E hE
  obtain ⟨D,hD,rfl⟩ := film_set hE
  rw [← Measure.map_apply tape_meas hD,he,Measure.map_apply tape_meas hD]

end Chord

end TetrominoDeposition.Cell
