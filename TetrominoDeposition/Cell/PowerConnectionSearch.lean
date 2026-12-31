/-
Le Chen. Read a fixed-input passage and its visited set with a bounded search. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionRoute
public import TetrominoDeposition.Cell.SpatialWords
public import TetrominoDeposition.Ring.DyadicBox.Concatenate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

open Ring.Lift Ring.Confined

variable {n : Counts} {M : Bits} {s t : Time} {x y q : ℤ} {u : ℝ}
  {cs : List ℤ} {k : ℕ} {w : Set Time}

lemma short_list (hr : Route n (marks M) s y w cs x q) (hd : ¬chain n s k y w) :
    cs.length < k := by
  induction hr generalizing k with
  | stop =>
    cases k
    · exact (hd trivial).elim
    · simp
  | @step z W r i g c l a p hu hf hit last read _ ih =>
    cases k with
    | zero => exact (hd trivial).elim
    | succ k =>
      have h : Last n (marks M) z W r i g := ⟨hu, hf, hit, last⟩
      exact Nat.succ_lt_succ (ih (h.shorter hd read))

lemma visit_bound (hr : Route n (marks M) s y w cs x q) :
    ∀ z ∈ seen y (Ring.Lift.visits y cs), |z - y| ≤ (cs.length : ℤ) := by
  induction hr with
  | stop => simp [Ring.Lift.visits, seen]
  | @step z W r i g c l a p _ hf hit _ read _ ih =>
    obtain ⟨he, hc⟩ := fits_launch (cell_fit M) hf hit read
    simp only [Finset.mem_singleton, Finset.mem_insert] at he hc
    have eq := sub_eq_zero.mp he
    subst i
    rw [Ring.Lift.visits, seen_cons]
    intro j hj
    rcases hj with rfl | hj
    · rw [sub_self, abs_zero]
      exact Int.natCast_nonneg _
    have hx := abs_le.mp (ih j hj)
    rw [abs_le, List.length_cons, Nat.cast_succ]
    omega

/-- All offers from other inputs are below u when the search has
fewer than k launches, even for negative u. -/
def startPay (k : ℕ) (x : ℤ) (u : ℝ) : Profile ℝ :=
  fun z => if z = x then 0 else u - k - 1

lemma score_of_route (hn : good n) (h : earns n M s t x y u) (k : ℕ) :
    u ≤ flow realStep n (marks M) s (startPay k x u) t y := by
  obtain ⟨q, cs, hr, hq⟩ := h
  have e := (profile_max (b := marks M) (s := s) (t := t) (y := y)
    hn (startPay k x u)).2 ⟨(cs, x, q), hr, rfl⟩
  exact hq.trans (by simpa [offer, startPay] using e)

lemma trace_of_score (hn : good n) (hd : ¬chain n s k y (Ioc s t))
    (h : u ≤ flow realStep n (marks M) s (startPay k x u) t y) :
    ∃ q V, traceLine n M s (Ioc s t) y x q V ∧
      (∀ z ∈ V, |(z : ℝ) - y| ≤ k) ∧ u ≤ q := by
  obtain ⟨⟨cs, z, q⟩, hr, e⟩ := (profile_max (b := marks M) (s := s) (t := t)
    (y := y) hn (startPay k x u)).1
  change Route n (marks M) s y (Ioc s t) cs z q at hr
  have hi : u ≤ startPay k x u z + q := h.trans e.ge
  have hk := short_list hr hd
  have hz : z = x := by
    by_contra hne
    simp only [startPay, ite_eq_right hne] at hi
    have hq : (q : ℝ) ≤ k := by
      exact_mod_cast ((cell_size hr).2.2.trans (Int.ofNat_le.mpr hk.le))
    linarith
  subst z
  refine ⟨q, _, ⟨cs, hr, rfl⟩, fun z hz => ?_, by simpa [startPay] using hi⟩
  exact_mod_cast (visit_bound hr z hz).trans (Int.ofNat_le.mpr hk.le)

end TetrominoDeposition.Cell.PowerConnection
