/-
Le Chen. A physical row on either interval, with a reachable zero. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleReaderTarget
public import TetrominoDeposition.Endgame.TripleOffersFinite
public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.Stay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Incoming

open Graphical

variable {N : Counts} {b : Marks} {s t : Time} {a : Offers.Row} {v c : ℝ}
  {g : ℕ → Counts × Marks → Offers.Row}

/-- A row to zero on a physical interval, with a common centering c. -/
def Represents (N : Counts) (b : Marks) (s t : Time) (c : ℝ) (a : Offers.Row) : Prop :=
  ∀ i : ℤ, (Cell.passage N b s t i 0 = ⊥ → a i = (false, 0)) ∧
    ∀ q : ℤ, Cell.passage N b s t i 0 = ↑q → a i = (true, (q : ℝ) - c)

lemma initial (hg : ReadsPassage v g) (h : good N) (b : Marks) (n : ℕ) :
    Represents N b 0 n (n * v) (g n (N, b)) :=
  hg.2 n N h b

/-- The translated interval (0,n] uses exactly the routes of (n,2n]. -/
lemma later (hg : ReadsPassage v g) (h : good N) (b : Marks) (n : ℕ) :
    Represents N b n (2 * (n : Time)) (n * v) (g n (Cell.resumeAt n (N, b))) := by
  let x := Cell.resumeAt n (N, b)
  obtain ⟨hx, he⟩ := Cell.resume_routes h n b
  intro i
  have hw : Cell.weightsAt x.1 x.2 0 n i 0 = Cell.weightsAt N b n (2 * (n : Time)) i 0 := by
    ext q
    apply exists_congr
    intro cs
    simpa only [add_zero, two_mul] using he ⟨(0, n), bot_le⟩ 0 cs i q
  have hp : Cell.passage x.1 x.2 0 n i 0 = Cell.passage N b n (2 * (n : Time)) i 0 := by
    unfold Cell.passage
    rw [hw]
  rw [← hp]
  exact hg.2 n x.1 hx x.2 i

lemma zero_flag (ha : Represents N b s t c a) (h : good N) (hst : s ≤ t) :
    (a 0).1 = true := by
  have hn : Cell.passage N b s t 0 0 ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) (Cell.passage_stay h hst)
  obtain ⟨q, hq, _⟩ := Cell.optimal_weight h hst hn
  rw [(ha 0).2 q hq]

lemma sites_nonempty (ha : Represents N b s t c a) (h : good N) (hst : s ≤ t) (r : ℕ) :
    (Offers.sites r a).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Offers.zero_in _, zero_flag ha h hst⟩⟩

lemma in_radius {i : ℤ} {r : ℕ} : i ∈ Gaussian.radius r ↔ distance i 0 ≤ (r : ℝ) := by
  simp only [Gaussian.radius, Finset.mem_Icc, distance, Int.cast_zero, sub_zero, abs_le]
  norm_cast

end TetrominoDeposition.Endgame.Triple.Incoming
