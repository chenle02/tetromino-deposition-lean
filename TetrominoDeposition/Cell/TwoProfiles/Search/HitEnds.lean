/-
Le Chen. A successful attempt gives one start reaching both ends. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.Attempt
public import TetrominoDeposition.Cell.TwoProfiles.Search.Swap
public import TetrominoDeposition.Endgame.LocalPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame

/-- Summing a multiple of h gives the multiple of the sum. -/
lemma path_smul (F : Catalogue × ℝ → ℤ × ℤ) (s : Time) (a : ℝ) (h : ℤ × ℤ → ℝ) (j : ℕ)
    (x : Catalogue) (u : Fin j → ℝ) (y : ℤ) :
    (pathFrom F s (fun zq => a * h zq) j x u y).2 = a * (pathFrom F s h j x u y).2 := by
  induction j generalizing x with
  | zero => simp [pathFrom]
  | succ j ih =>
    simp only [pathFrom, ih (resumeAt s x) (coinSplit j u).2,
      path_fst F s (fun zq => a * h zq) h j (resumeAt s x) (coinSplit j u).2 y]
    ring

variable {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits}

/-- One path with a bounded accumulated shortfall carries a good route. -/
lemma onSpace_route {G : Catalogue × ℝ → ℤ × ℤ} {s : Time} {v b c L : ℝ} (hc : 0 < c)
    (hb : 0 < b) (j : ℕ) (y : ℤ) (p : Ω × (ℕ → ℝ)) (hn : good (N p.1))
    (hL : (onSpace G s (shortfall c b (s * v)) N M j y p).2 ≤ L) :
    ∃ a ∈ weightsAt (N p.1) (marks (M p.1)) 0 ((j : Time) * s)
        (onSpace G s (shortfall c b (s * v)) N M j y p).1 y,
      (j : ℝ) * (s * v) - b / c * L ≤ a := by
  let h : ℤ × ℤ → ℝ := fun zq => b / c * shortfall c b (s * v) zq
  have hh : ∀ zq : ℤ × ℤ, (s:ℝ) * v ≤ zq.2 + h zq := fun zq => by
    have e : h zq = max 0 ((s:ℝ) * v - zq.2) := by
      simp only [h, shortfall]; field_simp
    rw [e]
    linarith [le_max_right 0 ((s:ℝ) * v - zq.2)]
  obtain ⟨a, ha, hK⟩ := path_route (F := G) (s := s) hh j (catOf N M p.1) hn
    (firstCoins j p.2) y
  rw [path_fst (safeStep G s) s h (shortfall c b (s * v))] at ha
  rw [path_smul] at hK
  refine ⟨a, ha, ?_⟩
  have h1 : b / c * (onSpace G s (shortfall c b (s * v)) N M j y p).2 ≤ b / c * L :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  unfold onSpace at h1
  linarith

/-- The cost of success with j windows of scale b (Chapter 15). -/
def endCost (N : Ω → Counts) (M : Ω → Bits) (t : Time) (m : ℕ) (v e : ℝ) (ω : Ω) : ℝ :=
  2 * e + max 0 (height (N ω) (M ω) t 0 0 - t * v) + max 0 (height (N ω) (M ω) t m 0 - t * v)

/-- On success the start of the path from m reaches 0 and m over (0,t], with
flat losses at most the cost. -/
lemma hit_ends {F : Bool → Catalogue × ℝ → ℤ × ℤ} {t : Time} {v b c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hb : 0 < b) {m j : ℕ} (hm : 0 < m) (hj : 0 < j) {p : Ω × (ℕ → ℝ)} (hn : good (N p.1))
    (hp : p ∈ hit F (t / j) v b c C N M m j) :
    let x := (onSpace (F false) (t / j) (shortfall c b ((t / j : Time) * v)) N M j m p).1
    passage (N p.1) (marks (M p.1)) 0 t x 0 ≠ ⊥ ∧ passage (N p.1) (marks (M p.1)) 0 t x m ≠ ⊥ ∧
      height (N p.1) (M p.1) t 0 0 - fromStart (N p.1) (marks (M p.1)) t x 0 ≤
        endCost N M t m v (b / c * ((C + 1) * j)) p.1 ∧
      height (N p.1) (M p.1) t m 0 - fromStart (N p.1) (marks (M p.1)) t x m ≤
        endCost N M t m v (b / c * ((C + 1) * j)) p.1 := by
  intro x
  obtain ⟨hx, h0, hm'⟩ := hp
  obtain ⟨Q₀, r₀, w₀⟩ := onSpace_route hc hb j 0 p hn h0
  obtain ⟨Qₘ, rₘ, wₘ⟩ := onSpace_route hc hb j m p hn hm'
  have hjt : (j : Time) ≠ 0 := by exact_mod_cast hj.ne'
  have ht : (j : Time) * (t / j) = t := mul_div_cancel₀ t hjt
  have htr : (j : ℝ) * (((t / j : Time) : ℝ) * v) = t * v := by
    rw [← mul_assoc]; congr 1
    exact_mod_cast congrArg NNReal.toReal ht
  rw [ht] at r₀ rₘ
  rw [htr] at w₀ wₘ
  obtain ⟨n₀, nₘ, l₀, lₘ⟩ := swap_both_ends hn (by exact_mod_cast hm : (0:ℤ) < m) r₀ rₘ hx
  have a1 := le_max_right 0 (height (N p.1) (M p.1) t 0 0 - t * v)
  have a2 := le_max_right 0 (height (N p.1) (M p.1) t m 0 - t * v)
  have a3 := le_max_left 0 (height (N p.1) (M p.1) t 0 0 - t * v)
  have a4 : 0 ≤ b / c * ((C + 1) * j) := by positivity
  refine ⟨n₀, nₘ, l₀.trans ?_, lₘ.trans ?_⟩ <;>
  · simp only [endCost, height] at *
    linarith

end TetrominoDeposition.Cell.TwoProfiles
