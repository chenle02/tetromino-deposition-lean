/-
Le Chen. The finite maximum and the incoming routes in a window. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleReaderSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Incoming

open Graphical

variable {N : Counts} {b : Marks} {s t : Time} {a : Offers.Row} {c : ℝ}
  {i q : ℤ} {cs : List ℤ} {r : ℕ}

/-- The centered maximum plus the centering is a realized route value. -/
lemma attain (ha : Represents N b s t c a) (h : good N) (hst : s ≤ t)
    (r : ℕ) (X : Profile ℝ) :
    ∃ i ∈ Gaussian.radius r, ∃ q cs, Route N b s 0 (Set.Ioc s t) cs i q ∧
      Offers.best r a X + c = X i + (q : ℝ) := by
  have hn := sites_nonempty ha h hst r
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hn (fun i => X i + (a i).2)
  obtain ⟨hr, hf⟩ := Finset.mem_filter.mp hi
  have hp : Cell.passage N b s t i 0 ≠ ⊥ := by
    intro hb
    rw [(ha i).1 hb] at hf
    contradiction
  obtain ⟨q, hq, cs, hw⟩ := Cell.optimal_weight h hst hp
  refine ⟨i, hr, q, cs, hw, ?_⟩
  rw [Offers.best, dite_eq_left hn, Gaussian.offered, he, (ha i).2 q hq]
  simp [add_assoc]

/-- Every realized value from an allowed start is bounded by this maximum. -/
lemma route_le (ha : Represents N b s t c a) (h : good N) (hst : s ≤ t)
    (X : Profile ℝ) (hi : i ∈ Gaussian.radius r) (hp : Route N b s 0 (Set.Ioc s t) cs i q) :
    X i + (q : ℝ) ≤ Offers.best r a X + c := by
  have hw : q ∈ Cell.weightsAt N b s t i 0 := ⟨cs, hp⟩
  have hn := ne_bot_of_le_ne_bot WithBot.coe_ne_bot (Cell.best_weight h hst hw)
  obtain ⟨k, hk, _⟩ := Cell.optimal_weight h hst hn
  have hle : (q : ℝ) ≤ k := by exact_mod_cast ((Cell.passage_coe h hst).mp hk).2 hw
  have he := (ha i).2 k hk
  have hs : i ∈ Offers.sites r a := Finset.mem_filter.mpr ⟨hi, by rw [he]⟩
  rw [Offers.best, dite_eq_left (show (Offers.sites r a).Nonempty from ⟨i, hs⟩), Gaussian.offered]
  have hu := Finset.le_sup' (fun j => X j + (a j).2) hs
  refine le_trans ?_ (add_le_add_left hu c)
  rw [he]
  simpa [add_assoc] using hle

lemma stay_le (ha : Represents N b s t c a) (h : good N) (hst : s ≤ t)
    (X : Profile ℝ) (r : ℕ) : X 0 ≤ Offers.best r a X + c := by
  obtain ⟨cs, q, hp, hq⟩ := Cell.self_route (flow_answer reads_raise h b s 0 t 0)
  exact (le_add_of_nonneg_right (show (0 : ℝ) ≤ q by exact_mod_cast hq)).trans
    (route_le ha h hst X (Offers.zero_in r) hp)

end TetrominoDeposition.Endgame.Triple.Incoming
