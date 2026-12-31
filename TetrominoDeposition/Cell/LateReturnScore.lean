/-
Le Chen. The larger contact and the location of all new winners. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateReturnField

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw

universe u

namespace LateReturn

lemma second_edge {i k : ℤ} {d : ℕ} (h : (d:ℤ) < |i-k|) : (d:ℤ) ≤ |i-(k+1)| := by
  have ht := abs_sub_le i (k+1) k
  rw [add_sub_cancel_left, abs_one] at ht
  omega

/-- No site at distance at least d can win. Both boundary sites,
including the second one at distance exactly d, keep their totals. -/
lemma gain {Z : Board} {r r' : Profile ℝ} {m m' h B : ℝ} {i k : ℤ} {d : ℕ}
    (old : evaluates Z r m) (new : evaluates Z r' m')
    (gt : m < m') (cap : m' ≤ m + (B-1)*h) (far : (d:ℤ) < |i-k|)
    (near : Near Z k r h) (same : ∀ j, Z j ≠ ⊥ → (d:ℤ) ≤ |i-j| → r' j = r j) :
    located Z k r' i d (B*h) := by
  have eq : ∀ j, (d:ℤ) ≤ |i-j| → Z j + (r' j : Value) = Z j + (r j : Value) := by
    intro j hj
    by_cases e : Z j = ⊥
    · simp [e]
    rw [same j e hj]
  have bnd : ((m' - B*h : ℝ) : Value) ≤ ((m-h : ℝ) : Value) :=
    WithBot.coe_le_coe.mpr (by linarith)
  rw [Near, worth_eq old] at near
  rw [located, Near, worth_eq new, eq k far.le, eq (k+1) (second_edge far)]
  refine ⟨far, ⟨bnd.trans near.1, bnd.trans near.2⟩, ?_⟩
  intro j hj
  by_contra! h
  rw [eq j h.le] at hj
  exact gt.not_ge (WithBot.coe_le_coe.mp (hj.ge.trans (evaluates_le old j)))

/-- Successful draws meet the measurable returned event, without
reconstructing a new sample point of the original probability space. -/
lemma improved_returned {n : Counts} {b : Bits} {x : ClockField} {t s : Time}
    {y a i : ℤ} {d : ℕ} {h B : ℝ} (hn : good n) (hst : s ≤ t) (hy : 1 ≤ y)
    (far : (d:ℤ) < |i - cut n (marks b) t s y a|)
    (contact : Contact n (marks b) t s y a h)
    (p : Improved n b x t s y a i d h B) : x ∈ returned t s y a i d (B*h) := by
  have he : ∀ q, race x t s y a q = race (fieldOf n b) t s y a q := by
    intro q
    rw [race, race, p.1]
  filter_upwards [stable_race hn hst b hy a, p.2] with q hq hp
  obtain ⟨⟨m', hm, h₁, h₂⟩, hs⟩ := hp
  rw [he, hq.1, hq.2]
  exact gain (joint_best hn hst (marks b) y a) hm h₁ h₂ far
    ((near_contact hn hst (marks b) y a h).mpr contact) hs

end LateReturn

end TetrominoDeposition.Cell
