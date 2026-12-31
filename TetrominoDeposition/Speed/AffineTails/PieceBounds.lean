/-
Le Chen. Unit (iii) AffineTails: per-piece inner bounds from `maxScore` bounds.
If the box maximum `maxScore` on window `(c, t]` is at most `Bsc`, then any path
passage witness from `x` to `y` with `y` in the box has centred piece reward plus
penalty at most `Bsc - (h/2)|x - y - ν(t - c)|`. Also `maxScore` is bounded on a
window interval containing at most one ring time by the jump allowance.
-/
module

public import TetrominoDeposition.Speed.AffineTails.RingGap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}

lemma wScoreR_eq_zero_of_wCT_right (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) (y : ℤ) (t : Time) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω)) :
    wScoreR P N B read u ν θ y (wCT t t) ω = 0 := by
  have hw : wCT t t = (⟨(t, t), le_rfl⟩ : Window) := wCT_eq le_rfl
  rw [wScoreR_eq_lScoreR_sub, hw, lScoreR_eq_lineScore hread_eq u ν θ y _ ω hgood he]
  rw [lineScore_instant_at hgood t (u + θ)]
  ring

lemma maxScore_le_of_one_ring_window (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac : ℝ) (L : ℕ) (i : ℤ) (J₀ G δ : ℝ)
    (hJ₀b : ∀ θ ∈ slopes2 hfrac, 4 + 4 * |u + θ| ≤ J₀) (hG : ∀ θ ∈ slopes2 hfrac, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    (t S_hor : Time) (htS : t ≤ S_hor) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (hL : 1 ≤ L) {x1 : ℝ} (hx10 : 0 ≤ x1) (hx1t : x1 ≤ (t : ℝ))
    (hdist : (t : ℝ) - x1 ≤ δ)
    (honly : ∀ r₁ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t (boxI L i)),
      ∀ r₂ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t (boxI L i)),
        r₁ ∈ Ioc x1 (t : ℝ) → r₂ ∈ Ioc x1 (t : ℝ) → r₁ = r₂) :
    maxScore P N B read u ν (boxI L i) (slopes2 hfrac) t x1 ω ≤ J₀ + δ * G := by
  have hJne : (boxI L i).Nonempty := boxI_nonempty hL i
  have hΘne : (slopes2 hfrac).Nonempty := slopes2_nonempty hfrac
  have hG0 : (0 : ℝ) ≤ G := le_trans (abs_nonneg _) (hG hfrac (by rw [mem_slopes2]; exact Or.inr rfl))
  apply maxScore_le_of hJne hΘne
  intro y hy θ hθ
  have hw := wScoreR_jump_left_le (P := P) (N := N) (B := B) (read := read) hread_eq u ν θ hy htS ω hgood he
    hx10 hx1t (le_refl t) honly
  rw [toNNReal_coe_time t, wScoreR_eq_zero_of_wCT_right hread_eq u ν θ y t ω hgood he] at hw
  have hvel := (abs_le.mp (hG θ hθ)).1
  have hv_le : -(velocity P N (marks ∘ B) u + ν * θ) ≤ G := by linarith
  have hx1_le_t : (0 : ℝ) ≤ (t : ℝ) - x1 := by linarith
  have hm : (x1 - (t : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ) ≤ ((t : ℝ) - x1) * G := by
    have h1 := mul_le_mul_of_nonneg_left hv_le hx1_le_t
    nlinarith
  have hmδ : ((t : ℝ) - x1) * G ≤ δ * G := mul_le_mul_of_nonneg_right hdist hG0
  have hJ := hJ₀b θ hθ
  linarith

/-- Piece inner bound from a box `maxScore` bound on window `(c, t]`. -/
lemma piece_inner_le_of_maxScore_le (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac : ℝ) (hfrac_pos : 0 < hfrac) (L : ℕ) (i : ℤ) (Bsc : ℝ)
    {c t : Time} (hc : c ≤ t) {x y q : ℤ} (hy : y ∈ boxI L i)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (hpass : passage (N ω) (marks (B ω)) c t x y = (↑q : WithBot ℤ))
    (g : ℝ) (hg : g = velocity P N (marks ∘ B) u)
    (hmax : maxScore P N B read u ν (boxI L i) (slopes2 hfrac) t (c : ℝ) ω ≤ Bsc) :
    (q : ℝ) + u * ((x : ℝ) - y) - ((t : ℝ) - c) * g +
        hfrac / 2 * |(x : ℝ) - y - ν * ((t : ℝ) - c)| ≤
      Bsc - hfrac / 2 * |(x : ℝ) - y - ν * ((t : ℝ) - c)| := by
  have hθp : hfrac ∈ slopes2 hfrac := by rw [mem_slopes2]; exact Or.inr rfl
  have hθn : (-hfrac) ∈ slopes2 hfrac := by rw [mem_slopes2]; exact Or.inl rfl
  have hw1 := le_maxScore (P := P) (N := N) (B := B) (read := read) (u := u) (ν := ν)
    (J := boxI L i) (Θ := slopes2 hfrac) (t := t) (x := (c : ℝ)) (ω := ω) (y := y) (θ := hfrac) hy hθp
  have hw2 := le_maxScore (P := P) (N := N) (B := B) (read := read) (u := u) (ν := ν)
    (J := boxI L i) (Θ := slopes2 hfrac) (t := t) (x := (c : ℝ)) (ω := ω) (y := y) (θ := -hfrac) hy hθn
  have hw_eq : wCT (Real.toNNReal (c : ℝ)) t = (⟨(c, t), hc⟩ : Window) := by
    rw [toNNReal_coe_time c]
    exact wCT_eq hc
  rw [hw_eq, wScoreR_eq_winAffineScore hread_eq u ν hfrac y _ ω hgood he] at hw1
  rw [hw_eq, wScoreR_eq_winAffineScore hread_eq u ν (-hfrac) y _ ω hgood he] at hw2
  exact firstInner_le_of_two_scores_pen P N B Bsc hc hfrac_pos ω g hg hgood he hpass
    (le_trans hw1 hmax) (le_trans hw2 hmax)

end AffineTails
end TetrominoDeposition.Speed
