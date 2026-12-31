/-
Le Chen. Unit (iii) AffineTails: general-box `maxScore` bounds at grid stops and
real cuts from `fstopJ` non-stop above a cut and `endNonStopJ`, using the
one-ring jump bound. These discharge the per-piece `maxScore` bounds used in
`PC.piece_inner_bounds`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.ShiftChain
public import TetrominoDeposition.Speed.AffineTails.PieceBounds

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

lemma maxScore_le_of_near_nonstop_J (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (J₀ G δ : ℝ)
    (hJ₀b : ∀ θ ∈ slopes2 hfrac, 4 + 4 * |u + θ| ≤ J₀) (hG : ∀ θ ∈ slopes2 hfrac, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    (t S_hor : Time) (htS : t ≤ S_hor) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    {x1 x2 R : ℝ} (hx10 : 0 ≤ x1) (hx12 : x1 ≤ x2) (hx2t : x2 ≤ (t : ℝ))
    (hnon : maxScore P N B read u ν J (slopes2 hfrac) t x2 ω ≤ R)
    (hdist : x2 - x1 ≤ δ)
    (honly : ∀ r₁ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
      ∀ r₂ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
        r₁ ∈ Ioc x1 x2 → r₂ ∈ Ioc x1 x2 → r₁ = r₂) :
    maxScore P N B read u ν J (slopes2 hfrac) t x1 ω ≤ R + (J₀ + δ * G) := by
  have hΘne : (slopes2 hfrac).Nonempty := slopes2_nonempty hfrac
  have hG0 : (0 : ℝ) ≤ G := le_trans (abs_nonneg _) (hG hfrac (by rw [mem_slopes2]; exact Or.inr rfl))
  have hJ₀0 : (0 : ℝ) ≤ J₀ := by
    have h1 := hJ₀b hfrac (by rw [mem_slopes2]; exact Or.inr rfl)
    have h2 : (0 : ℝ) ≤ 4 + 4 * |u + hfrac| := by positivity
    linarith
  have hjump := maxScore_jump_left_le (P := P) (N := N) (B := B) (read := read) hread_eq u ν hJne hΘne
    (J := J) (Θ := slopes2 hfrac) (t := t) (S_hor := S_hor) htS (J₀ := J₀) (G := G) hJ₀0 hJ₀b hG0 hG
    ω hgood he hx10 hx12 hx2t honly
  have hmul : (x2 - x1) * G ≤ δ * G := mul_le_mul_of_nonneg_right hdist hG0
  linarith

lemma maxScore_at_right_cut_le_zero (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (t : Time) (ω : S)
    (hgood : good (N ω)) (he : exactDepth (N ω)) :
    maxScore P N B read u ν J (slopes2 hfrac) t (t : ℝ) ω ≤ 0 := by
  have hΘne : (slopes2 hfrac).Nonempty := slopes2_nonempty hfrac
  apply maxScore_le_of hJne hΘne
  intro y hy θ hθ
  rw [toNNReal_coe_time t, wScoreR_eq_zero_of_wCT_right hread_eq u ν θ y t ω hgood he]

lemma maxScore_le_of_one_ring_window_J (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (J₀ G δ : ℝ)
    (hJ₀b : ∀ θ ∈ slopes2 hfrac, 4 + 4 * |u + θ| ≤ J₀) (hG : ∀ θ ∈ slopes2 hfrac, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    (t S_hor : Time) (htS : t ≤ S_hor) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    {x1 : ℝ} (hx10 : 0 ≤ x1) (hx1t : x1 ≤ (t : ℝ)) (hdist : (t : ℝ) - x1 ≤ δ)
    (honly : ∀ r₁ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
      ∀ r₂ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
        r₁ ∈ Ioc x1 (t : ℝ) → r₂ ∈ Ioc x1 (t : ℝ) → r₁ = r₂) :
    maxScore P N B read u ν J (slopes2 hfrac) t x1 ω ≤ J₀ + δ * G := by
  have hnon : maxScore P N B read u ν J (slopes2 hfrac) t (t : ℝ) ω ≤ 0 :=
    maxScore_at_right_cut_le_zero hread_eq u ν hfrac J hJne t ω hgood he
  have h := maxScore_le_of_near_nonstop_J hread_eq u ν hfrac J hJne J₀ G δ hJ₀b hG t S_hor htS ω hgood he
    (x1 := x1) (x2 := (t : ℝ)) (R := 0) hx10 hx1t (le_refl (t : ℝ)) hnon hdist honly
  linarith

lemma maxScore_le_of_fstopJ_above_at {u ν h R : ℝ} {J : Finset ℤ} {Cand : Time → Finset Time}
    {t c q' : Time} {ω : S}
    (hAc : ω ∈ fstopJ P N B read u ν h R J Cand t c) (hq' : q' ∈ Cand t) (hcc' : c < q') :
    maxScore P N B read u ν J (slopes2 h) t (q' : ℝ) ω ≤ R := by
  have h2 := (mem_fstopJ (P := P) (read := read)).mp hAc |>.2 q' hq' hcc'
  exact not_lt.mp h2

lemma maxScore_le_of_fstopJ_cut_lt {u ν h R : ℝ} {J : Finset ℤ} (hR0 : 0 < R) (hJne : J.Nonempty)
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    {Cand : Time → Finset Time} {t c : Time} {ω : S} (hω : good (N ω)) (he : exactDepth (N ω))
    (hAc : ω ∈ fstopJ P N B read u ν h R J Cand t c) (hc : c ∈ Cand t)
    (hCand_le : ∀ c ∈ Cand t, c ≤ t) :
    c < t := by
  have hgt : R < maxScore P N B read u ν J (slopes2 h) t (c : ℝ) ω := (mem_fstopJ (P := P) (read := read)).mp hAc |>.1
  have hc_le : c ≤ t := hCand_le c hc
  have hne : c ≠ t := by
    intro heq
    subst c
    have hzero : maxScore P N B read u ν J (slopes2 h) t (t : ℝ) ω ≤ 0 :=
      maxScore_at_right_cut_le_zero hread_eq u ν h J hJne t ω hω he
    linarith
  exact lt_of_le_of_ne hc_le hne

lemma fstopJ_maxScore_le_of_next_grid (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (J₀ G δ : ℝ)
    (hJ₀b : ∀ θ ∈ slopes2 hfrac, 4 + 4 * |u + θ| ≤ J₀) (hG : ∀ θ ∈ slopes2 hfrac, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    (t S_hor : Time) (htS : t ≤ S_hor) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (Cand : Time → Finset Time) (hCand_le : ∀ c ∈ Cand t, c ≤ t)
    {R : ℝ} {c q' : Time} (hAc : ω ∈ fstopJ P N B read u ν hfrac R J Cand t c)
    (hq'C : q' ∈ Cand t) (hcc' : c < q') (hdist : (q' : ℝ) - (c : ℝ) ≤ δ)
    (honly : ∀ r₁ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
      ∀ r₂ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
        r₁ ∈ Ioc (c : ℝ) (q' : ℝ) → r₂ ∈ Ioc (c : ℝ) (q' : ℝ) → r₁ = r₂) :
    maxScore P N B read u ν J (slopes2 hfrac) t (c : ℝ) ω ≤ R + (J₀ + δ * G) := by
  have hnon := maxScore_le_of_fstopJ_above_at hAc hq'C hcc'
  have hqt : (q' : ℝ) ≤ (t : ℝ) := by exact_mod_cast hCand_le q' hq'C
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have hccR : (c : ℝ) ≤ (q' : ℝ) := by exact_mod_cast le_of_lt hcc'
  exact maxScore_le_of_near_nonstop_J hread_eq u ν hfrac J hJne J₀ G δ hJ₀b hG t S_hor htS ω hgood he
    (x1 := (c : ℝ)) (x2 := (q' : ℝ)) (R := R) hc0 hccR hqt hnon hdist honly

/-- Uniform short-interval ring condition for a box `J` at window end `t`. -/
def ShortRingOK (N : S → Counts) (_hfrac : ℝ) (J : Finset ℤ) (t S_hor : Time) (δ : ℝ) (ω : S) : Prop :=
  ∀ x1 x2 : ℝ, 0 ≤ x1 → x1 ≤ x2 → x2 - x1 ≤ δ →
    ∀ r₁ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
      ∀ r₂ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
        r₁ ∈ Ioc x1 x2 → r₂ ∈ Ioc x1 x2 → r₁ = r₂

lemma endNonStopJ_maxScore_le_real_cut (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (J₀ G δ R : ℝ) (hR0 : 0 ≤ R)
    (hJ₀b : ∀ θ ∈ slopes2 hfrac, 4 + 4 * |u + θ| ≤ J₀) (hG : ∀ θ ∈ slopes2 hfrac, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    (t S_hor : Time) (htS : t ≤ S_hor) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (Cand : Time → Finset Time) (hCand_le : ∀ c ∈ Cand t, c ≤ t)
    (hgrid_next : ∀ x : ℝ, 0 ≤ x → x + δ ≤ (t : ℝ) → ∃ g : Time, g ∈ Cand t ∧ x < (g : ℝ) ∧ (g : ℝ) ≤ x + δ)
    (hshort : ShortRingOK N hfrac J t S_hor δ ω)
    (hE : ω ∈ endNonStopJ P N B read u ν hfrac R J Cand t) {a : Time} (ha : a ≤ t) :
    maxScore P N B read u ν J (slopes2 hfrac) t (a : ℝ) ω ≤ R + (J₀ + δ * G) := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
  have hat : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast ha
  by_cases hfit : (a : ℝ) + δ ≤ (t : ℝ)
  · obtain ⟨g, hgC, hag, hgle⟩ := hgrid_next (a : ℝ) ha0 hfit
    have hnon : maxScore P N B read u ν J (slopes2 hfrac) t (g : ℝ) ω ≤ R :=
      maxScore_le_of_endNonStopJ_at hE hgC
    have hgt : (g : ℝ) ≤ (t : ℝ) := by exact_mod_cast hCand_le g hgC
    have hag' : (a : ℝ) ≤ (g : ℝ) := le_of_lt hag
    have hdist : (g : ℝ) - (a : ℝ) ≤ δ := by linarith
    exact maxScore_le_of_near_nonstop_J hread_eq u ν hfrac J hJne J₀ G δ hJ₀b hG t S_hor htS ω hgood he
      (x1 := (a : ℝ)) (x2 := (g : ℝ)) (R := R) ha0 hag' hgt hnon hdist
      (hshort (a : ℝ) (g : ℝ) ha0 hag' hdist)
  · have hdist : (t : ℝ) - (a : ℝ) ≤ δ := by linarith
    have h1 := maxScore_le_of_one_ring_window_J hread_eq u ν hfrac J hJne J₀ G δ hJ₀b hG t S_hor htS ω hgood he
      ha0 hat hdist (hshort (a : ℝ) (t : ℝ) ha0 hat hdist)
    linarith

lemma fstopJ_maxScore_le_above_real_cut (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (J₀ G δ R : ℝ) (hR0 : 0 ≤ R)
    (hJ₀b : ∀ θ ∈ slopes2 hfrac, 4 + 4 * |u + θ| ≤ J₀) (hG : ∀ θ ∈ slopes2 hfrac, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    (t S_hor : Time) (htS : t ≤ S_hor) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (Cand : Time → Finset Time) (hCand_le : ∀ c ∈ Cand t, c ≤ t)
    (hgrid_next : ∀ x : ℝ, 0 ≤ x → x + δ ≤ (t : ℝ) → ∃ g : Time, g ∈ Cand t ∧ x < (g : ℝ) ∧ (g : ℝ) ≤ x + δ)
    (hshort : ShortRingOK N hfrac J t S_hor δ ω)
    {c : Time} (hAc : ω ∈ fstopJ P N B read u ν hfrac R J Cand t c) (_hcC : c ∈ Cand t)
    {a : Time} (hca : (c : ℝ) ≤ (a : ℝ)) (ha : a ≤ t) :
    maxScore P N B read u ν J (slopes2 hfrac) t (a : ℝ) ω ≤ R + (J₀ + δ * G) := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
  have hat : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast ha
  by_cases hfit : (a : ℝ) + δ ≤ (t : ℝ)
  · obtain ⟨g, hgC, hag, hgle⟩ := hgrid_next (a : ℝ) ha0 hfit
    have hcgR : (c : ℝ) < (g : ℝ) := by linarith
    have hcg : c < g := by exact_mod_cast hcgR
    have hnon : maxScore P N B read u ν J (slopes2 hfrac) t (g : ℝ) ω ≤ R :=
      maxScore_le_of_fstopJ_above_at hAc hgC hcg
    have hgt : (g : ℝ) ≤ (t : ℝ) := by exact_mod_cast hCand_le g hgC
    have hag' : (a : ℝ) ≤ (g : ℝ) := le_of_lt hag
    have hdist : (g : ℝ) - (a : ℝ) ≤ δ := by linarith
    exact maxScore_le_of_near_nonstop_J hread_eq u ν hfrac J hJne J₀ G δ hJ₀b hG t S_hor htS ω hgood he
      (x1 := (a : ℝ)) (x2 := (g : ℝ)) (R := R) ha0 hag' hgt hnon hdist
      (hshort (a : ℝ) (g : ℝ) ha0 hag' hdist)
  · have hdist : (t : ℝ) - (a : ℝ) ≤ δ := by linarith
    have h1 := maxScore_le_of_one_ring_window_J hread_eq u ν hfrac J hJne J₀ G δ hJ₀b hG t S_hor htS ω hgood he
      ha0 hat hdist (hshort (a : ℝ) (t : ℝ) ha0 hat hdist)
    linarith

end AffineTails
end TetrominoDeposition.Speed
