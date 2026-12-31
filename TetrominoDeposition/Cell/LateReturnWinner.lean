/-
Le Chen. One winner for every counted site. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateReturnTarget
public import TetrominoDeposition.Cell.LateChangeGate

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw

universe u

namespace LateReturn

open Classical in
/-- The first maximizing site in a fixed enumeration. -/
def first (f : ℤ → Value) (m : ℝ) : ℤ :=
  if e : ∃ n : ℕ, f (Denumerable.ofNat ℤ n) = m then Denumerable.ofNat ℤ (Nat.find e) else 0

lemma first_spec {f : ℤ → Value} {m : ℝ} (h : ∃ j, f j = m) : f (first f m) = m := by
  classical
  obtain ⟨j, hj⟩ := h
  have e : ∃ n : ℕ, f (Denumerable.ofNat ℤ n) = m :=
    ⟨Encodable.encode j, by rwa [Denumerable.ofNat_encode]⟩
  rw [first, dite_eq_left e]
  exact Nat.find_spec e

def winner (Z : Board) (r : Profile ℝ) : ℤ :=
  first (fun j => Z j + (r j : Value)) (worth Z r)

lemma winner_spec {Z : Board} {r : Profile ℝ} {m : ℝ} (e : evaluates Z r m) :
    Z (winner Z r) + (r (winner Z r) : Value) = m := by
  unfold winner
  rw [worth_eq e]
  exact first_spec (f := fun j => Z j + (r j : Value)) e.1

lemma winner_congr {Z : Board} {r r' : Profile ℝ} (he : ∀ j, Z j ≠ ⊥ → r j = r' j) :
    winner Z r = winner Z r' := by
  have h : (fun j => Z j + (r j : Value)) = fun j => Z j + (r' j : Value) := by
    funext j
    by_cases hj : Z j = ⊥
    · simp [hj]
    rw [he _ hj]
  rw [winner, winner, worth_congr he, h]

def race (x : ClockField) (t s : Time) (y a : ℤ) (q : ℕ) : Race :=
  (fieldWord (-q : ℤ) (2*q+2) (t-s) (prefixAt s x)).foldl
    (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 a)

/-- Any statistic of the two finite words with countable letter space. -/
lemma read_meas {E : Type*} [MeasurableSpace E] (t s : Time) (y a : ℤ) (q : ℕ)
    (F : Race → Profile ℝ → E) :
    Measurable fun x => F (race x t s y a q) (reward x s q) := by
  let _ : MeasurableSpace (List Launch) := ⊤
  have : MeasurableSingletonClass (List Launch) := ⟨fun _ => trivial⟩
  let f := fun p : List Launch × List Launch =>
    F (p.1.foldl (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 a))
      ((p.2.map (restore (-q : ℤ) (2*q+2))).foldr readRow Competition.flat)
  exact (measurable_of_countable f).comp
    (((fieldWord_meas (-q : ℤ) (2*q+2) (t-s)).comp
      (restart_meas (fun _ => s))).prodMk (fieldWord_meas (-q : ℤ) (2*q+2) s))

variable {n : Counts} {t s : Time} {y : ℤ}

lemma stable_race (hn : good n) (hst : s ≤ t) (b : Bits) (hy : 1 ≤ y) (a : ℤ) :
    ∀ᶠ q : ℕ in atTop,
      score (race (fieldOf n b) t s y a q).original = joint n (marks b) t s y a ∧
      (race (fieldOf n b) t s y a q).cut = cut n (marks b) t s y a := by
  filter_upwards [race_line hn hst b y hy a] with q hq
  simp only [race, prefixAt, fieldWord_restart _ _ hn.1 _ hst]
  exact ⟨hq.1, hq.2.1⟩

lemma stable_reward (hn : good n) (hst : s ≤ t) (b : Bits) (y a : ℤ) :
    ∀ᶠ q : ℕ in atTop, ∀ j, joint n (marks b) t s y a j ≠ ⊥ →
      reward (fieldOf n b) s q j = rest n (marks b) s j := by
  refine (joint_support hn hst (marks b) y a).eventually_all.mpr fun j _ => ?_
  filter_upwards [(rest_line hn b s j).2] with q hq
  rw [reward, fieldWord_box _ _ hn.1, ← raw_word _ _ hn.1]
  exact hq

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- One choice before i and before the slot. -/
lemma common_winner (hc : MarkedClocks α μ N M) (hst : s ≤ t) (hy : 1 ≤ y) (a : ℤ) :
    ∃ W : Ω → ℤ, AEMeasurable W μ ∧ ∀ᵐ w ∂μ, total (N w) (marks (M w)) t s y a (W w) =
      ((best (N w) (marks (M w)) t y a : ℝ) : Value) := by
  refine ⟨fun w => winner (joint (N w) (marks (M w)) t s y a) (rest (N w) (marks (M w)) s),
    ?_, ?_⟩
  · refine aemeasurable_of_tendsto_metrizable_ae atTop
      (fun q : ℕ => ((read_meas t s y a q (fun p r => winner (score p.original) r)).comp
        (clocks_meas hc)).aemeasurable) ?_
    filter_upwards [search_event hc.1] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [stable_race hw.1 hst (M w) hy a,
      stable_reward hw.1 hst (M w) y a] with q hq he
    simp only [Function.comp_apply, clocksOf, hq.1]
    exact (winner_congr he).symm
  · filter_upwards [search_event hc.1] with w hw
    exact winner_spec (joint_best hw.1 hst (marks (M w)) y a)

end LateReturn

end TetrominoDeposition.Cell
