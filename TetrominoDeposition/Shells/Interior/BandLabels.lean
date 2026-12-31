/-
Le Chen. Countable lists of weights and observation sites in a time band. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.BandStamp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

/-- Prices for exterior segments will be read at this list of cuts.
A rational upper approximation to each weight is enough. -/
abbrev Label := (n : ℕ) × (Fin n → Stamp × ℤ × ℚ)

namespace Label

def cut (l : Label) (a b : ℝ) (j : Fin l.1) : Layer := stamp a b (l.2 j).1
def pos (l : Label) (j : Fin l.1) : ℤ := (l.2 j).2.1
def wt (l : Label) (j : Fin l.1) : ℝ := (l.2 j).2.2

def Fits (l : Label) (a b : ℝ) (J : Set ℤ) (k : ℕ) : Prop :=
  (∀ j, ProbeIn a b (l.cut a b j) ∧ l.pos j ∈ J ∧ 0 ≤ l.wt j) ∧
    (∑ j, l.wt j) < k

def Collects (l : Label) (a b : ℝ) (p : History) : Prop :=
  1 ≤ ∑ j, if p.site (l.cut a b j) = l.pos j then l.wt j else 0

def Covers (l : Label) (a b v d : ℝ) (J : Set ℤ) (X : AxisZ) : Prop :=
  ∀ p, BoxCrossing v a b d J X p → l.Collects a b p

end Label

lemma round_weights {n : ℕ} (w : Fin n → ℝ) {k : ℝ} (h : (∑ j, w j) < k) :
    ∃ q : Fin n → ℚ, (∀ j, w j ≤ q j) ∧ (∑ j, (q j : ℝ)) < k := by
  let ε := (k - ∑ j, w j) / (n + 1 : ℝ)
  have hn : (0 : ℝ) < n + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have he : 0 < ε := div_pos (sub_pos.mpr h) hn
  choose q hq hq' using fun j => exists_rat_btwn (lt_add_of_pos_right (w j) he)
  refine ⟨q,fun j => (hq j).le,?_⟩
  have ha : ε * (n + 1 : ℝ) = k - ∑ j, w j := div_mul_cancel₀ _ hn.ne'
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => (hq' j).le) ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [he,ha]

end TetrominoDeposition.Shells.Interior
