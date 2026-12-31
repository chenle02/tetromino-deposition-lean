/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmExpansion
public import TetrominoDeposition.Cell.LegCut
public import TetrominoDeposition.Cell.LegBound
public import TetrominoDeposition.Cell.PartitionRangesClosure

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

def crossed (f : Film) (s : Time) (x y : ℤ) (w p : ℝ) :=
  ∃ k : ℤ, probe (initialWindow s) x y k (tape f) ∧ p = piecePay w x y k

lemma shift_probe (hf : readyFilm f) (t s : Time) (k : ℤ) (x y q : ℤ) :
    probe (initialWindow s) (x+k) (y+k) q (tape (roll k (excerpt t s f))) ↔
      probe (initialWindow s) x y q (tape (excerpt t s f)) := by
  have hr : good (late t f).val.1 := (resume_routes hf.1 t f.val.2).1
  rw [excerpt,roll_early]
  change probe (initialWindow s) (x+k) (y+k) q (stopped (shift (-k) (late t f).val.1)
    (shiftMarks (-k) (late t f).val.2) s) ↔
      probe (initialWindow s) x y q (stopped (late t f).val.1 (late t f).val.2 s)
  rw [past_probe (regular_shift hr.1 (-k)) _ (show (initialWindow s).val.2 ≤ s from le_rfl),
    past_probe hr.1 _ (show (initialWindow s).val.2 ≤ s from le_rfl)]
  simpa using (probe_shift (w:=initialWindow s) (x:=x+k) (y:=y+k) (q:=q)
    (b:=(late t f).val.2) hr (-k))

lemma crossed.roll (hf : readyFilm f) (h : crossed (excerpt t s f) s x y w p) (k : ℤ) :
    crossed (roll k (excerpt t s f)) s (x+k) (y+k) w p := by
  obtain ⟨q,hq,hp⟩ := h
  refine ⟨q,(shift_probe hf t s k _ _ _).mpr hq,?_⟩
  rw [hp]
  simp [piecePay]

lemma probe_excerpt (hf : readyFilm f) (t s : Time) (x y q : ℤ) :
    probe (initialWindow s) x y q (tape (excerpt t s f)) ↔
      (q : WithBot ℤ) ≤ passage (frames f) f.val.2 t (t+s) x y := by
  have hr := resume_routes hf.1 t f.val.2
  change probe (initialWindow s) x y q
    (stopped (resumeAt t (frames f,f.val.2)).1 (resumeAt t (frames f,f.val.2)).2 s) ↔ _
  rw [past_probe hr.1.1 _ (show (initialWindow s).val.2 ≤ s from le_rfl),probe_iff hr.1]
  have he (cs : List ℤ) (k : ℤ) := hr.2 (initialWindow s) y cs x k
  simp only [initialWindow,add_zero] at he
  simp only [weightsAt,mem_ofPred_eq,initialWindow,he]
  constructor
  · rintro ⟨k,⟨cs,h⟩,hq⟩
    exact (WithBot.coe_le_coe.mpr hq).trans (best_weight hf.1 le_self_add ⟨cs,h⟩)
  intro hp
  obtain ⟨k,e,cs,hk⟩ := optimal_weight hf.1 le_self_add
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hp))
  rw [e,WithBot.coe_le_coe] at hp
  exact ⟨k,⟨cs,hk⟩,hp⟩

end Chord

end TetrominoDeposition.Cell
