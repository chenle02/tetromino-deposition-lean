/-
Le Chen. The fresh row and the gain use the same initial interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleReaderOffers
public import TetrominoDeposition.Cell.RealMaximum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Incoming

open Graphical

variable {N : Counts} {A : Cell.Bits} {s : Time} {a : Offers.Row} {c : ℝ}
  {i y q : ℤ} {cs : List ℤ}

lemma path_le (h : good N) (X : Profile ℝ)
    (hp : Route N (Cell.marks A) 0 y (Set.Ioc 0 s) cs i q) :
    X i + (q : ℝ) ≤ height N A s y X :=
  (Cell.profile_max h X).2 ⟨(cs, i, q), hp, rfl⟩

lemma take_path (h : good N) (A : Cell.Bits) (s : Time) (y : ℤ) (X : Profile ℝ) :
    ∃ cs i q, Route N (Cell.marks A) 0 y (Set.Ioc 0 s) cs i q ∧
      X i + (q : ℝ) = height N A s y X := by
  obtain ⟨⟨cs, i, q⟩, hp, he⟩ :=
    (Cell.profile_max (b := Cell.marks A) (s := 0) (t := s) (y := y) h X).1
  exact ⟨cs, i, q, hp, he⟩

lemma start_value (ha : Represents N (Cell.marks A) 0 s c a) (h : good N)
    (r : ℕ) (X : Profile ℝ) :
    limited .start 0 r N A s X = Offers.best r a X + c := by
  unfold limited
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨i, hi, q, cs, hp, he⟩ := attain ha h bot_le r X
    exact ⟨(cs, i, q), ⟨hp, in_radius.mp hi⟩, he.symm⟩
  · rintro _ ⟨⟨cs, i, q⟩, ⟨hp, hi⟩, rfl⟩
    exact route_le ha h bot_le X (in_radius.mpr hi) hp

lemma fresh_cost {Ω : Type*} (data : LocalData Ω) (a : Ω → Offers.Row) (n r : ℕ)
    (w : Ω × Profile ℝ) (h : good (data.N w.1)) (hp : w.2 0 = 0)
    (ha : Represents (data.N w.1) (Cell.marks (data.A w.1)) 0 n (n * data.v) (a w.1)) :
    readFresh r (localFresh data a n w) .loss = data.loss .start n 0 r w := by
  simp only [readFresh, localFresh, LocalData.loss, LocalData.gain, hp, start_value ha h]
  push_cast
  ring

end TetrominoDeposition.Endgame.Triple.Incoming
