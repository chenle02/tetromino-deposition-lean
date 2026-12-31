/-
Le Chen. T:sh-order, I10c. A countable test for the inward connections in P:sh-bar-count
III.1, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsProofMesh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Joins

open Graphical Cell Ring.Join

/-- Round strictly inward even at integer times. -/
def leftCut (s : Time) := ⌊(s : ℝ)⌋₊ + 1
def rightCut (r : Time) := ⌈(r : ℝ)⌉₊ - 1

lemma left_bounds (s : Time) :
    s < (leftCut s : Time) ∧ ((leftCut s : Time) : ℝ) ≤ (s : ℝ) + 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, leftCut, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _,by linarith [Nat.floor_le s.coe_nonneg]⟩

lemma right_bounds {r : Time} (hr : 0 < r) :
    (rightCut r : Time) < r ∧ (r : ℝ) - 1 ≤ ((rightCut r : Time) : ℝ) := by
  have hp : 0 < (r : ℝ) := hr
  have hn : 1 ≤ ⌈(r : ℝ)⌉₊ := Nat.ceil_pos.mpr hp
  rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, rightCut, Nat.cast_sub hn, Nat.cast_one]
  constructor
  · linarith [Nat.ceil_lt_add_one hp.le]
  · linarith [Nat.le_ceil (r : ℝ)]

/-- The integer threshold charges for the original real duration. -/
def threshold (v K : ℝ) (s r : Time) : ℤ := ⌈4*v*((r : ℝ)-s) - K⌉

lemma round_join {n : Counts} {s r : Time} {x y : ℤ} {v K : ℝ}
    (hn : regular n) (hsr : s < r) (h : InnerConnection n full (4*v) s r x y K) :
    leftCut s ≤ rightCut r ∧
      reaches (leftCut s) (rightCut r) x y (threshold v K s r) n := by
  obtain ⟨a,b,cs,q,ha,hab,hb,hw,hq⟩ := h
  have hu : (leftCut s : Time) ≤ a := NNReal.coe_le_coe.mp ((left_bounds s).2.trans ha)
  have ht : b ≤ (rightCut r : Time) := NNReal.coe_le_coe.mp
    (le_trans (by linarith : (b : ℝ) ≤ (r : ℝ) - 1)
      (right_bounds ((show (0:Time) ≤ s from zero_le).trans_lt hsr)).2)
  have fit := (hu.trans hab).trans ht
  refine ⟨by exact_mod_cast fit,(reaches_iff hn fit).mpr ?_⟩
  obtain ⟨w,d,hd,hd₀⟩ := last_word (route_stay hn full x b (rightCut r))
  obtain ⟨l,e,he,he₀⟩ := last_word (route_stay hn full y (leftCut s) a)
  have hj := join_weighted hu (hab.trans ht) (join_weighted hab ht hd hw) he
  refine ⟨_,_,hj,Int.ceil_le.mpr ?_⟩
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd₀
  have he' : (0 : ℝ) ≤ e := by exact_mod_cast he₀
  push_cast
  linarith

/-- Whether a test is needed is determined before reading the clocks.
All real endpoints enter only this deterministic predicate. -/
abbrev Requests := Time → Time → ℤ → ℤ → Prop

def asked (G : Requests) (v K : ℝ) (i j : ℕ) (x y q : ℤ) :=
  ∃ s r, G s r x y ∧ i = leftCut s ∧ j = rightCut r ∧ q = threshold v K s r

def event (G : Requests) (v K : ℝ) : Set Counts :=
  {n | ∀ (i j : ℕ) (x y q : ℤ), asked G v K i j x y q →
    i ≤ j ∧ reaches i j x y q n}

lemma event_meas (G : Requests) (v K : ℝ) : MeasurableSet (event G v K) :=
  test_forall fun i => test_forall fun j => test_forall fun x =>
    test_forall fun y => test_forall fun q => test_imp (test_const _)
      ((test_const (i ≤ j)).inter (reaches_meas i j x y q))

def Fits (G : Requests) (e : Time) (T : ℝ) : Prop :=
  ∀ s r x y, G s r x y → e ≤ s ∧ s < r ∧ (r : ℝ) ≤ (e : ℝ) + T

lemma event_local {e : Time} {T : ℝ} {G : Requests} (fit : Fits G e T)
    (v K : ℝ) (n m : Counts) (hn : regular n) (hm : regular m)
    (eq : ∀ i (t : Time), e ≤ t → (t : ℝ) ≤ (e : ℝ)+T → (ring n i t ↔ ring m i t)) :
    n ∈ event G v K ↔ m ∈ event G v K := by
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun x =>
    forall_congr' fun y => forall_congr' fun q => forall_congr' fun h => ?_
  obtain ⟨s,r,hg,rfl,rfl,rfl⟩ := h
  obtain ⟨he,hsr,hr⟩ := fit s r x y hg
  refine and_congr_right fun hij => reaches_local hn hm (by exact_mod_cast hij) ?_
  intro z t ht ht'
  have h₁ := (he.trans (left_bounds s).1.le).trans ht.le
  have h₂ := ht'.trans (right_bounds ((show (0:Time) ≤ s from zero_le).trans_lt hsr)).1.le
  exact eq z t h₁ ((NNReal.coe_le_coe.mpr h₂).trans hr)

lemma event_of_routes {e : Time} {T : ℝ} {G : Requests} (fit : Fits G e T)
    {v K : ℝ} {n : Counts} (hn : regular n)
    (h : ∀ s r x y, G s r x y → InnerConnection n full (4*v) s r x y K) : n ∈ event G v K := by
  rintro _ _ x y _ ⟨s,r,hg,rfl,rfl,rfl⟩
  exact round_join hn (fit s r x y hg).2.1 (h s r x y hg)

end TetrominoDeposition.Sh.Upright.Joins
