/-
Le Chen. Proof of L:mix-a35, sixth part: the end pieces, deterministic.
Each end walk and the stay next to it are one route over a short interval, so `Priced` bounds
its cost. The upper end is approached from below, and the piece left out costs as little as
wanted. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Joins.Pair
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {ω : S}

lemma physical_mono (X : Diagram S) {s r : ℝ} (h : s ≤ r) : X.physical s ≤ X.physical r :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right h X.pos.le)

lemma physical_lt (X : Diagram S) {s r : ℝ} (hs : 0 ≤ s) (h : s < r) :
    X.physical s < X.physical r :=
  (Real.toNNReal_lt_toNNReal_iff (div_pos (hs.trans_lt h) X.pos)).2
    (div_lt_div_of_pos_right h X.pos)

/-- Links over consecutive intervals of ages are one link, and the costs add. -/
lemma Linked.trans {s p q : ℝ} {x y z : ℤ} {K₁ K₂ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (later : Linked X (s + p) q x z K₁ ω) (earlier : Linked X s p z y K₂ ω) :
    Linked X s (p + q) x y (K₁ + K₂) ω := by
  obtain ⟨l, d, h1, h2⟩ := later
  obtain ⟨e, a, h3, h4⟩ := earlier
  have h5 := join_route (physical_mono X (by linarith : s ≤ s + p))
    (physical_mono X (by linarith : s + p ≤ s + p + q)) h1 h3
  rw [add_assoc] at h5
  refine ⟨_, _, h5, ?_⟩
  push_cast
  linarith

/-- A route that ends just below the upper age joins the two ages, at any end layers. -/
lemma connects_below {s c r : ℝ} {x y : ℤ} {K ε : ℝ} (hn : regular (X.N ω)) (hs : 0 ≤ s)
    (hsc : s ≤ c) (hcr : c < r) (h : Linked X s (c - s) x y K ω)
    (hε : (r - c) * (X.speed 0 + X.drift) ≤ ε) : Connects X s r x y (K + ε) ω := by
  obtain ⟨cs, q, h1, h2⟩ := h
  rw [add_sub_cancel] at h1
  have j : Joined (X.N ω) (X.B ω) 0 (X.physical s) (X.physical r) x y (-q) :=
    joined_inner hn le_rfl (physical_mono X hsc) (physical_lt X (hs.trans hsc) hcr) h1 (by simp)
  intro w hi ho
  obtain ⟨q', V, h3, h4⟩ := j w hi ho
  refine ⟨q', V, h3, ?_⟩
  have h5 : (q : ℝ) ≤ q' := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 X.d_pos.le
  linarith

/-- The stay at a site over an interval is a route. -/
lemma stay_route (hn : regular (X.N ω)) (a b : Time) (x : ℤ) :
    ∃ cs q, Route (X.N ω) (marks (X.B ω)) a x (Ioc a b) cs x q := by
  obtain ⟨p, -, cs, h, -⟩ :=
    Ring.Box.stays (w := Ioc a b) (a := a) (b := b) hn (X.B ω) x subset_rfl
  exact ⟨cs, p, h⟩

/-- The end pieces. The middle link runs from the grid age g₁ to the grid age g₂. The walk at the
upper end lies in (g₂, b'], the one at the lower end in (a', g₁]. If the two windows are priced,
the ages s and r are joined, and the two ends cost at most 165 R. -/
lemma connects_ends {s a' g₁ g₂ b' r : ℝ} {A₁ G₁ G₂ B₂ : Time} {Y₁ Y₂ : Finset ℤ}
    {x xh yh y : ℤ} {K R : ℝ} (hn : regular (X.N ω)) (hR : 1 ≤ R) (hs : 0 ≤ s) (h1 : s ≤ a')
    (h2 : a' ≤ g₁) (h3 : g₁ ≤ g₂) (h4 : g₂ ≤ b') (h5 : b' < r) (e1 : (G₁ : ℝ) = g₁)
    (e2 : (G₂ : ℝ) = g₂) (hA : (A₁ : ℝ) ≤ s) (hB : r ≤ B₂) (l1 : g₁ - A₁ ≤ 2 * R)
    (l2 : B₂ - g₂ ≤ 2 * R) (p1 : Priced X A₁ G₁ Y₁ R ω) (p2 : Priced X G₂ B₂ Y₂ R ω)
    (hx : x ∈ Y₂) (hy : yh ∈ Y₁)
    (top : ∃ cs q, Route (X.N ω) (marks (X.B ω)) (X.physical g₂) x
      (Ioc (X.physical g₂) (X.physical b')) cs xh q)
    (mid : Linked X g₁ (g₂ - g₁) xh yh K ω)
    (bot : ∃ cs q, Route (X.N ω) (marks (X.B ω)) (X.physical a') yh
      (Ioc (X.physical a') (X.physical g₁)) cs y q) :
    Connects X s r x y (K + 165 * R) ω := by
  have hR0 : 0 ≤ R := by linarith
  -- an age c just below r
  obtain ⟨c, c1, c2, c3⟩ : ∃ c, b' ≤ c ∧ c < r ∧ (r - c) * (X.speed 0 + X.drift) ≤ R := by
    set W := |X.speed 0 + X.drift| + 1
    have hW : 0 < W := by positivity
    set δ := min (r - b') (R / W)
    have h6 : 0 < δ := lt_min (by linarith) (by positivity)
    refine ⟨r - δ, by linarith [min_le_left (r - b') (R / W)], by linarith, ?_⟩
    have h7 : X.speed 0 + X.drift ≤ W := by linarith [le_abs_self (X.speed 0 + X.drift)]
    calc (r - (r - δ)) * (X.speed 0 + X.drift) = δ * (X.speed 0 + X.drift) := by ring
      _ ≤ δ * W := mul_le_mul_of_nonneg_left h7 h6.le
      _ ≤ R / W * W := mul_le_mul_of_nonneg_right (min_le_right _ _) hW.le
      _ = R := div_mul_cancel₀ _ hW.ne'
  have hc0 : 0 ≤ c := by linarith
  -- the upper piece
  have up : Linked X g₂ (c - g₂) x xh (82 * R) ω := by
    obtain ⟨cs, q, hq⟩ := top
    obtain ⟨cs', q', hq'⟩ := stay_route hn (X.physical b') (X.physical c) x
    have j := join_route (physical_mono X h4) (physical_mono X c1) hq' hq
    refine ⟨_, _, by rw [add_sub_cancel]; exact j, ?_⟩
    have := p2.cost X hR0 (by rw [e2]; exact l2) hx (a := G₂) (t := ⟨c, hc0⟩) le_rfl
      (NNReal.coe_le_coe.1 (by rw [e2]; exact h4.trans c1))
      (NNReal.coe_le_coe.1 (c2.le.trans hB)) (by rw [e2]; exact j)
    rw [e2] at this
    exact this
  -- the lower piece
  have low : Linked X s (g₁ - s) yh y (82 * R) ω := by
    obtain ⟨cs, q, hq⟩ := bot
    obtain ⟨cs', q', hq'⟩ := stay_route hn (X.physical s) (X.physical a') y
    have j := join_route (physical_mono X h1) (physical_mono X h2) hq hq'
    refine ⟨_, _, by rw [add_sub_cancel]; exact j, ?_⟩
    have := p1.cost X hR0 (by rw [e1]; exact l1) hy (a := ⟨s, hs⟩) (t := G₁)
      (NNReal.coe_le_coe.1 hA) (NNReal.coe_le_coe.1 (by rw [e1]; exact h1.trans h2)) le_rfl
      (by rw [e1]; exact j)
    rw [e1] at this
    exact this
  have m1 := Linked.trans (s := g₁) (p := g₂ - g₁) (q := c - g₂) (by linarith) (by linarith)
    (by rw [add_sub_cancel]; exact up) mid
  have m2 := Linked.trans (s := s) (p := g₁ - s) (q := g₂ - g₁ + (c - g₂)) (by linarith)
    (by linarith) (by rw [add_sub_cancel]; exact m1) low
  have m3 := connects_below hn hs (by linarith : s ≤ c) c2
    (by convert m2 using 1; ring) c3
  convert m3 using 1
  ring

end TetrominoDeposition.Mix.Joins
