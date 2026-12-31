/-
Le Chen. Absolute start windows at arbitrary output sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstReader
public import TetrominoDeposition.Endgame.TripleReaderSites
public import TetrominoDeposition.Endgame.LocalWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

variable {N : Counts} {b : Marks} {v : ℝ} {n k : ℕ} {a : Offers.Row}
  {i j q : ℤ} {cs : List ℤ}

lemma diagonal (ha : Reads N b v n j a) (h : good N) : (a j).1 = true := by
  have hn : Cell.passage N b 0 n j j ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) (Cell.passage_stay h bot_le)
  obtain ⟨q, hq, _⟩ := Cell.optimal_weight h bot_le hn
  rw [(ha j).2 q hq]

lemma route_le (ha : Reads N b v n j a) (h : good N) (X : Profile ℝ)
    (hi : i ∈ Gaussian.radius k) (hp : Route N b 0 j (Set.Ioc 0 n) cs i q) :
    X i + (q : ℝ) ≤ Offers.best k a X + n * v := by
  have hw : q ∈ Cell.weightsAt N b 0 n i j := ⟨cs, hp⟩
  have hn := ne_bot_of_le_ne_bot WithBot.coe_ne_bot (Cell.best_weight h bot_le hw)
  obtain ⟨l, hl, _⟩ := Cell.optimal_weight h bot_le hn
  have hle : (q : ℝ) ≤ l := by exact_mod_cast ((Cell.passage_coe h bot_le).mp hl).2 hw
  have he := (ha i).2 l hl
  have hs : i ∈ Offers.sites k a := Finset.mem_filter.mpr ⟨hi, by rw [he]⟩
  rw [Offers.best, dite_eq_left (show (Offers.sites k a).Nonempty from ⟨i, hs⟩),
    Gaussian.offered]
  have hu := Finset.le_sup' (fun j => X j + (a j).2) hs
  refine le_trans ?_ (add_le_add_left hu (n * v))
  rw [he]
  simpa [add_assoc] using hle

/-- The absolute start restriction admits all routes with the given start
in the cutoff. A diagonal route guarantees a nonempty maximum. -/
lemma best_max (ha : Reads N b v n j a) (h : good N)
    (hj : j ∈ Gaussian.radius k) (X : Profile ℝ) :
    IsGreatest (Endgame.offer X '' {p ∈ routes N b 0 n j | p.2.1 ∈ Gaussian.radius k})
      (Offers.best k a X + n * v) := by
  constructor
  · have hn : (Offers.sites k a).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨hj, diagonal ha h⟩⟩
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hn (fun i => X i + (a i).2)
    obtain ⟨hr, hf⟩ := Finset.mem_filter.mp hi
    have hp : Cell.passage N b 0 n i j ≠ ⊥ := by
      intro hb
      rw [(ha i).1 hb] at hf
      contradiction
    obtain ⟨q, hq, cs, hw⟩ := Cell.optimal_weight h bot_le hp
    refine ⟨(cs, i, q), ⟨hw, hr⟩, ?_⟩
    rw [Offers.best, dite_eq_left hn, Gaussian.offered, he, (ha i).2 q hq]
    simp [Endgame.offer, add_assoc]
  · rintro _ ⟨⟨cs, i, q⟩, ⟨hp, hi⟩, rfl⟩
    exact route_le ha h X hi hp

end TetrominoDeposition.Endgame.Triple.FirstInterval
