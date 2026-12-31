/-
Le Chen. P:sh-chord A3, Chapter 20. L:power-ranges (Chapter 14), short intervals or a high
threshold. Use a union over all integer sites in the strip with the absolute tilt bound. Adapted
from Cell/SmallSiteTail and ShortStrip.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Tail

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

def SiteEstimate (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (a C q : ℝ) :=
  ∀ l : Time, 1 ≤ (l:ℝ) → ∀ w : ℝ, |w| < a → ∀ z : ℤ, ∀ e : ℝ, 0 < e →
    P.real {ω | e < |markError P N M 0 l w z ω|} ≤
      (C*longScale (1/1000) l/e)^(10000*q+2)

lemma small_site_tail_jar [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (ht : 1 ≤ T)
    (hq : 8 ≤ q) (hl : 1 ≤ (l:ℝ)) (hs : (l:ℝ) ≤ L) (hL : L ≤ tp T 1002)
    (hh : tp T 499 ≤ h) (hA : 1 ≤ A) (hp : 1 ≤ p)
    (hC : C ≤ tp T 1) (hC' : 0 < C) (he : e = pieceTolerance L (A*h) l)
    (hw : |w| < a) (hf : SiteEstimate P N M a C q)
    (hcase : (l:ℝ) ≤ tp T 960 ∨ tp T 510 ≤ p*e) (t : Time) (z : ℤ) :
    P.real (highSiteEvent N M (velocity P N M) t l w (p*e) z)*p^2 ≤ T^(-15*q) := by
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := zero_lt_one.trans_le hp
  have h₃ := zero_lt_one.trans_le hA
  have h₄ := (tp_pos ht _).trans_le hh
  have ht' : 0 < e := he.symm ▸ tolerance_pos (mul_pos h₃ h₄) h₁ (h₁.trans_le hs)
  have hu := site_factor ht hl hs hL hh hA hp hC he hcase
  have h₅ := (tail_at_site_jar hc t l w (p*e) z).trans (hf l hl w hw z _ (mul_pos h₂ ht'))
  refine (mul_le_mul_of_nonneg_right h₅ (sq_nonneg p)).trans
    (site_cost ht hq ?_ hu.1 h₂.le hu.2)
  unfold longScale
  positivity

lemma short_strip_jar [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (ht : 1 ≤ T)
    (hq : 8 ≤ q) (hl : 1 ≤ (l:ℝ)) (hs : (l:ℝ) ≤ L) (hL : L ≤ tp T 1002)
    (hh : tp T 499 ≤ h) (hA : 1 ≤ A) (hp : 1 ≤ p)
    (hC : C ≤ tp T 1) (hC' : 0 < C) (he : e = pieceTolerance L (A*h) l)
    (hw : |w| < a) (hf : SiteEstimate P N M a C q)
    (hcase : (l:ℝ) ≤ tp T 960 ∨ tp T 510 ≤ p*e)
    (hr : 1 ≤ r) (hr' : r ≤ T) (hR : 0 < R) (hR' : R^((12020:ℝ)) ≤ T)
    (hJ : 0 ≤ J) (hJ' : J+2 ≤ T^2) (t : Time) (X : ℝ) :
    P.real (highStrip N M (velocity P N M) t l w J (p*e) X)*p^2 ≤
      stripBudget R r q*((l:ℝ)/L)^2 := by
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := zero_lt_one.trans_le hp
  have h₃ := zero_lt_one.trans_le hA
  have h₄ := (tp_pos ht _).trans_le hh
  have ht' : 0 < e := he.symm ▸ tolerance_pos (mul_pos h₃ h₄) h₁ (h₁.trans_le hs)
  have h₅ : L ≤ T^2 := by
    rw [← Real.rpow_two]
    exact hL.trans (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1002:ℝ)/1000 ≤ 2))
  exact (single_strip_jar hJ (by positivity : 0 ≤ T^(-15*q)) (mul_pos h₂ ht') X
    (small_site_tail_jar hc ht hq hl hs hL hh hA hp hC hC' he hw hf hcase t)).trans
    ((mul_le_mul_of_nonneg_right hJ' (by positivity)).trans
      (very_small_budget ht hr hr' hq hR hR' hl hs h₅))

end TetrominoDeposition.Sh.Link.MarkRanges
