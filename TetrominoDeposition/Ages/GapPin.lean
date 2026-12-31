/-
Le Chen. Symmetric pinning at a random maximizing start. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapPinWinner
public import TetrominoDeposition.Ages.GapPinIntegral
public import TetrominoDeposition.Ages.GapRowEvents
public import TetrominoDeposition.Ages.GapProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace TetrominoDeposition.Ages.Diagram.GapRow

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap ε δ : ℝ}

private lemma pin_cutoff {d : ℝ} (hd : 0 < d) (D : ℝ) (hδ : 0 < δ) :
    ∃ z : ℝ, 1 ≤ z ∧ D*Real.exp (-d*z) ≤ δ := by
  let z := max 1 (D/δ/d)
  have hz : D/δ ≤ d*z := (div_le_iff₀' hd).mp (le_max_right _ _)
  refine ⟨z,le_max_left _ _,?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀' hδ).mp (hz.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

private lemma symmetric_sites (Y : X.GapRow ν cap) [IsProbabilityMeasure ν]
    {n : ℕ} {A η : ℝ}
    (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε/2*Y.B n < |Y.dev n P i|} ≤ η/2)
    (i : ℤ) (hi : |(i:ℝ)| ≤ A*Y.W n) :
    ν.real {P | ε*Y.B n < |P i + P (-i)|} ≤ η := by
  have hm := hp (-i) (by simpa only [Int.cast_neg,abs_neg] using hi)
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hp i hi) hm).trans_eq (by ring)))
  intro P h
  have he : P i + P (-i) = Y.dev n P i + Y.dev n P (-i) := by
    rw [dev,dev,affine,affine,Int.cast_neg]
    ring
  have hs := lt_of_lt_of_le h ((congrArg abs he).le.trans (abs_add_le _ _))
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have h₁ : |Y.dev n P i| ≤ ε/2*Y.B n := le_of_not_gt hn
  change ε/2*Y.B n < |Y.dev n P (-i)|
  linarith only [hs,h₁]

lemma pin (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ Z : Ω → ℤ,
      (∀ᵐ ω ∂X.law, X.HasScore 0 (Y.time n) 0 (Z ω) 0 ω (X.score 0 (Y.time n) 0 0 ω)) ∧
      (let p : Profile ℝ × Ω → ℝ := fun z => z.1 (Z z.2) + z.1 (-(Z z.2))
       Integrable p (ν.prod X.law) ∧ (∫ z, p z ∂ν.prod X.law) = 0 ∧
       (ν.prod X.law).real {z | ε*Y.B n < |p z|} ≤ δ) := by
  have hν := G.limit.1
  let η := min 1 (δ/2)
  have hη : 0 < η := lt_min zero_lt_one (half_pos hδ)
  obtain ⟨z,hz,hz'⟩ := pin_cutoff G.hd G.D (half_pos hδ)
  have hA : 1 ≤ max 1 (G.D*z) := le_max_left _ _
  filter_upwards [Y.point_small hA (half_pos hε) (half_pos hη) G] with n hp
  obtain ⟨Z,hm,hw,hi,ht⟩ := G.pin_winner (Y.one n)
  obtain ⟨hj,hj'⟩ := G.pin_pair_integral hm hi
  refine ⟨Z,hw,hj,hj',?_⟩
  let E := {ω | |(Z ω:ℝ)| ≤ G.D*z*Y.W n}
  have hu : X.law.real Eᶜ ≤ δ/2 := by
    refine (measureReal_mono ?_).trans ((ht z hz).trans hz')
    intro ω h
    change G.D*z*Y.W n < |(Z ω:ℝ)|
    exact lt_of_not_ge h
  have hsum : δ/2 + η ≤ δ := by linarith only [show η ≤ δ/2 from min_le_right _ _]
  refine le_trans (fiber_upper (show η ≤ 1 from min_le_left _ _) hη.le hu
    (hj.abs.aemeasurable.nullMeasurableSet_preimage (measurableSet_Ioi (a := ε*Y.B n))) ?_) hsum
  filter_upwards with ω hω
  exact Y.symmetric_sites hp (Z ω) (le_trans hω
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (G.W_pos (Y.one n)).le))

end TetrominoDeposition.Ages.Diagram.GapRow
