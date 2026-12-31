/-
Le Chen. Restrict the site at the cut by comparison with a whole path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleReaderStart
public import TetrominoDeposition.Endgame.TripleMiddleHeights
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Cell.WordValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Incoming

open Graphical

variable {N : Counts} {A : Cell.Bits} {s t : Time} {a : Offers.Row} {c : ℝ}

/-- Restoring the first height and the centering to the row maximum
gives a value between the path-restricted and unrestricted heights. -/
lemma middle_bounds (ha : Represents N (Cell.marks A) s t c a) (h : good N) (hst : s ≤ t)
    (r : ℕ) (X : Profile ℝ) (hp : X 0 = 0) :
    let H := fun i => height N A s i X
    let Y := fun i => H i - H 0
    limited .path 0 r N A t X ≤ Offers.best r a Y + c + H 0 ∧
    Offers.best r a Y + c + H 0 ≤ height N A t 0 X := by
  intro H Y
  constructor
  · unfold limited
    apply Real.sSup_le
    · rintro _ ⟨⟨cs, i, q⟩, ⟨hroute, hbox⟩, rfl⟩
      obtain ⟨j, l, e, k, d, hl, he, hcs, hq⟩ := Cell.cut_route bot_le hst hroute
      have hj : j = 0 + l.sum := congrArg (fun p : Trail => p.2.1) (Cell.route_value hl)
      have hr : j ∈ Gaussian.radius r := in_radius.mpr (hj.symm ▸ hbox l e hcs)
      have h₁ : X i + (k : ℝ) ≤ H j := path_le h X he
      have h₂ : H j - H 0 + (d : ℝ) ≤ Offers.best r a Y + c :=
        route_le ha h hst Y hr hl
      change X i + (q : ℝ) ≤ _
      change q = k + d at hq
      rw [hq, Int.cast_add]
      linarith only [h₁, h₂]
    · have hs := stay_le ha h hst Y r
      have hy : Y 0 = 0 := sub_self _
      obtain ⟨cs, q, hq, hn⟩ := Cell.self_route (flow_answer reads_raise h (Cell.marks A) 0 0 s 0)
      have hu : X 0 + (q : ℝ) ≤ H 0 := path_le h X hq
      exact add_nonneg (hy ▸ hs) ((add_nonneg hp.ge (by exact_mod_cast hn)).trans hu)
  · obtain ⟨j, _, d, l, hl, he⟩ := attain ha h hst r Y
    obtain ⟨e, i, k, hk, hi⟩ := take_path h A s j X
    have hu := path_le h X (Cell.join_route bot_le hst hl hk)
    rw [Int.cast_add] at hu
    change X i + (k : ℝ) = H j at hi
    rw [he]
    change H j - H 0 + (d : ℝ) + H 0 ≤ _
    linarith only [hi, hu]

lemma middle_cost {Ω : Type*} (data : LocalData Ω) (row : Ω → Offers.Row) (n r : ℕ)
    (w : Ω × Profile ℝ) (h : good (data.N w.1)) (hp : w.2 0 = 0)
    (ha : Represents (data.N w.1) (Cell.marks (data.A w.1)) n (2 * (n : Time))
      (n * data.v) (row w.1)) :
    0 ≤ readMiddle r (localMiddle data row n w) .loss ∧
      readMiddle r (localMiddle data row n w) .loss ≤ data.loss .path (2 * (n : Time)) 0 r w := by
  have hn : (n : Time) ≤ 2 * (n : Time) := by rw [two_mul]; exact le_add_self
  obtain ⟨hl, hu⟩ := middle_bounds ha h hn r w.2 hp
  simp only [readMiddle, AtCut.profile_at_pin (data := data) row n w hp]
  let V := Offers.best r (row w.1) (pinnedHeight data n w) + n * data.v +
    height (data.N w.1) (data.A w.1) n 0 w.2
  change _ ≤ V at hl
  change V ≤ _ at hu
  simp only [localMiddle, LocalData.gain, LocalData.loss]
  unfold V at hl hu
  push_cast
  constructor <;> linarith only [hl, hu]

end TetrominoDeposition.Endgame.Triple.Incoming
