/-
Le Chen. Proof: the last piece of a path, inside one cell of bounded
length. On the sticky clock its length and its S noise are those of L:mix-redraw, so the bound
does not depend on the fraction. No scale is used.
-/
module

public import TetrominoDeposition.Mix.PathPiece
public import TetrominoDeposition.Mix.BridgeTarget
public import TetrominoDeposition.Mix.RedrawTarget
import TetrominoDeposition.Mix.Bridge
import TetrominoDeposition.Mix.RedrawClosure
import TetrominoDeposition.Mix.TouchWins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)

/-- Each redraw that keeps its site has the reward r. Without it the path is one of reward zero. -/
lemma noise_zero {r : ℝ} (hr : 0 ≤ r) {n : Counts} {w : Noise} {a t : Time} {e : Bool} {x y : ℤ}
    {c : List ℤ} {q : ℝ} (h : NoiseRoute r n w a e t x c y q) :
    ∃ q₀, NoiseRoute 0 n w a e t x c y q₀ ∧ q ≤ q₀ + r * c.length := by
  induction h with
  | stop none => exact ⟨_, .stop none, by simp⟩
  | @step e t x u c rest y q hu hit last hc _ ih =>
    obtain ⟨q₀, h₀, hq⟩ := ih
    refine ⟨_, .step hu hit last hc h₀, ?_⟩
    have : (if c = 0 then r else 0) ≤ r := by split <;> simp [hr]
    rw [ite_self, List.length_cons]
    push_cast
    linarith

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The best path between the two ends of a path has a score, and at least its reward. -/
lemma runs_score {ω : S} (hn : good (X.N ω)) {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    {cs : List ℤ} {x y q : ℤ} (hq : runs X ω a (a+p) cs x y q) :
    ∃ k : ℤ, q ≤ k ∧ X.HasScore a p 0 x y ω (X.d * k - X.drift * p) := by
  have hw : q ∈ weightsAt (X.N ω) (marks (X.B ω)) (X.slab a p).val.1 (X.slab a p).val.2 x y := by
    refine ⟨cs, ?_⟩
    rw [X.slab_start, X.slab_finish ha hp]
    exact hq
  have hb := best_weight hn (X.slab a p).property hw
  obtain ⟨k, hk, -⟩ := optimal_weight hn (X.slab a p).property
    (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hb)
  rw [hk] at hb
  exact ⟨k, WithBot.coe_le_coe.1 hb, k, hk, by ring⟩

/-- Some path that starts in Y inside the cell from a to b makes more than 30 R choices, moves
farther than that, or collects more noise than 20 R. -/
def wild (R : ℝ) (a b : Time) (Y : Finset ℤ) : Set S :=
  {ω | ¬ ∀ x ∈ Y, ∀ t ∈ Icc a b, ∀ s ∈ Icc a t, ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ),
    NoiseRoute 0 (eClocks X ω) (sNoise X ω) s e t x c y q →
      (c.length : ℝ) ≤ 30 * R ∧ |(y : ℝ) - x| ≤ 30 * R ∧ |q| ≤ 20 * R}

lemma wild_prob {R : ℝ} {a b : Time} (hR : 1 ≤ R) (hab : a ≤ b) (hb : (b:ℝ) - a ≤ 2 * R)
    (Y : Finset ℤ) : X.law.real (wild X R a b Y) ≤ 3 * Y.card * Real.exp (-3 * R) := by
  have := X.prob
  exact redrawBound S X.law _ _ (Bridge.stickyBridge S X).1.toStickyNoise R a b Y hR hab hb

/-- For almost every point: off the exceptional set, every path inside the cell has a gain of at
most 50 R and a displacement of at most 30 R. -/
theorem short_piece : ∀ᵐ ω ∂X.law, ∀ (R : ℝ) (a b : Time) (Y : Finset ℤ), ω ∉ wild X R a b Y →
    ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ (cs : List ℤ) (x y q : ℤ), y ∈ Y →
      runs X ω s t cs x y q → gain X (t-s) q ≤ 50 * R ∧ |(x:ℝ) - y| ≤ 30 * R := by
  filter_upwards [(Bridge.stickyBridge S X).2, search_event X.clocks.1] with ω h hω
  intro R a b Y hY s t has hst htb cs x y q hy hq
  have hs : 0 ≤ s := a.2.trans has
  have hp : 0 ≤ t - s := sub_nonneg.2 hst
  rw [← add_sub_cancel s t] at hq
  obtain ⟨k, hk, hS⟩ := runs_score X hω.1 hs hp hq
  lift s to Time using hs
  obtain ⟨p, hp'⟩ : ∃ p : Time, (p:ℝ) = t - s := ⟨⟨t-s, hp⟩, rfl⟩
  rw [← hp'] at hS
  obtain ⟨⟨c, x', v⟩, ⟨hc, hx⟩, hv⟩ := ((h.2 s p y 0).2 x _).1 hS |>.1
  simp only [zero_mul, add_zero] at hv hx
  subst hx
  obtain ⟨q₀, h₀, hle⟩ := noise_zero X.d_pos.le hc
  have hsp : ((s + p : Time) : ℝ) = t := by rw [NNReal.coe_add, hp']; ring
  have hY' := not_not.1 hY y hy (s+p)
    ⟨has.trans (hst.trans hsp.ge), NNReal.coe_le_coe.1 (hsp.le.trans htb)⟩ s
    ⟨has, le_self_add⟩ true c x' q₀ h₀
  refine ⟨?_, hY'.2.1⟩
  have hd : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.property.2
  have hl : X.d * c.length ≤ 1 * c.length := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
  have hq' : X.d * q ≤ X.d * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) X.d_pos.le
  have hg : 0 ≤ (t - s) * X.speed 0 := mul_nonneg hp (speed_zero_nonneg X)
  have := le_abs_self q₀
  rw [hp'] at hv
  unfold gain
  linarith [hY'.1, hY'.2.2]

end TetrominoDeposition.Mix.PathMotion
