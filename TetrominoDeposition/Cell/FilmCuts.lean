/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmMeas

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

lemma late_zero (f : Film) : late 0 f = f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i t
    simp [late,resumeAt,tape,(f.property.1 i).1]
  funext p
  simp [late,resumeAt,tape,(f.property.1 p.1).1]

lemma late_add (t s : Time) (f : Film) : late s (late t f) = late (t+s) f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    have h₁ := (f.property.1 i).2.1 (le_self_add : t ≤ t+s)
    have h₂ := (f.property.1 i).2.1 (le_self_add : t+s ≤ t+s+u)
    simp only [late,resumeAt,tape,← add_assoc]
    omega
  funext p
  have h := (f.property.1 p.1).2.1 (le_self_add : t ≤ t+s)
  simp only [late,resumeAt,tape,← add_assoc,Nat.add_sub_of_le h]

lemma early_attach (t : Time) (f g : Film) : early t (attachFilm t f g) = early t f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    simp [early,atCut,stopped,attachFilm,prependRecord,tape,tsub_eq_zero_of_le
      (min_le_right u t),(g.property.1 i).1]
  funext p
  simp only [early,atCut,stopped,attachFilm,prependRecord,tape,min_self,tsub_self,
    (g.property.1 p.1).1,add_zero]
  by_cases h : p.2 < f.val.1 p.1 t <;> simp [h]

lemma late_attach (t : Time) (f g : Film) : late t (attachFilm t f g) = g := by
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    simp [late,attachFilm,prependRecord,resumeAt,tape,
      (g.property.1 i).1]
  funext p
  simp [late,resumeAt,attachFilm,prependRecord,tape,(g.property.1 p.1).1]

end Chord

end TetrominoDeposition.Cell
