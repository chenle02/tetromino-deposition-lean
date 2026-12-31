/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmOperations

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

def attachFilm (t : Time) (f g : Film) : Film := by
  refine ⟨prependRecord t (tape f) (tape g),?_,?_⟩
  · intro i
    obtain ⟨hz,hm,hc⟩ := f.property.1 i
    obtain ⟨hz',hm',hc'⟩ := g.property.1 i
    have hp : Monotone (fun u : Time => min u t) := fun _ _ h => min_le_min_right _ h
    have hq : Monotone (fun u : Time => u-t) := fun _ _ h => tsub_le_tsub_right h t
    have h : Monotone (fun u => f.val.1 i (min u t)+g.val.1 i (u-t)) :=
      fun _ _ h => Nat.add_le_add (hm (hp h)) (hm' (hq h))
    exact ⟨by simp [prependRecord,tape,hz,hz'],h,
      fun u => (timed_sample hc hp (by fun_prop) u).add (timed_sample hc' hq (by fun_prop) u),
      fun u => ⟨_,h.tendsto_leftLim u⟩⟩
  intro p
  simp only [prependRecord,tape]
  by_cases h : p.2 < f.val.1 p.1 t
  · rw [ite_eq_left h]
    exact f.property.2 _
  rw [ite_eq_right h]
  exact g.property.2 _

lemma early_meas (t : Time) : Measurable (early t) :=
  ((atCut_meas t).comp tape_meas).subtype_mk

lemma late_meas (t : Time) : Measurable (late t) :=
  ((resume_meas t).comp tape_meas).subtype_mk

lemma roll_meas (k : ℤ) : Measurable (roll k) := by
  have hm : Measurable (shift (-k) : Counts → Counts) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hb : Measurable (shiftMarks (-k)) := Measurable.of_eval fun _ => measurable_pi_apply _
  exact ((hm.comp tape_meas.fst).prodMk (hb.comp tape_meas.snd)).subtype_mk

end Chord

end TetrominoDeposition.Cell
