/-
Le Chen. One strict chord gives a smaller fluctuation power. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.EnvelopeExistence
public import TetrominoDeposition.Cell.EnvelopeInfimum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ChordSaving

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {M : Ω → Bits} {h : TailParameters}
  {g : ℝ → ℝ} {a w s x q k l K Y : ℝ}

lemma factor_one (hh : h.Valid) (hw : |w| < a) (hs : 1 ≤ s) :
    1 ≤ durationFactor h s * (edgeDist a w)^(-h.τ) * (max 1 (width g a s w x))^h.ε := by
  have hp := zero_lt_one.trans_le hs
  have hd : 1 ≤ durationFactor h s := by
    unfold durationFactor
    have h₁ : 1 ≤ s^((1:ℝ)/2-h.δ) :=
      Real.one_le_rpow hs (by linarith only [hh.room,hh.hε,hh.hδ])
    have h₂ := mul_nonneg hh.hζ.le (Real.rpow_nonneg hp.le ((1:ℝ)/2+h.δ))
    linarith only [h₁,h₂]
  have he : 1 ≤ (edgeDist a w)^(-h.τ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (lt_min zero_lt_one (sub_pos.mpr hw))
      (min_le_left _ _) (neg_nonpos.mpr hh.hτ.le)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd he)
    (Real.one_le_rpow (le_max_left _ _) hh.hε.le)

lemma envelope_eq (h : TailParameters) (k : ℝ) :
    envelope { h with K := k } g a w s x =
      k*(durationFactor h s * (edgeDist a w)^(-h.τ) * (max 1 (width g a s w x))^h.ε) := by
  change k * durationFactor h s * (edgeDist a w)^(-h.τ) * (max 1 (width g a s w x))^h.ε = _
  ring

lemma widen (hh : h.Valid) (hw : |w| < a) (hs : 1 ≤ s) (hx : 0 < x) (hq : 0 < q)
    (hk : 0 ≤ k) (hl : k ≤ l) :
    (envelope { h with K := k } g a w s x/x)^q ≤ (envelope { h with K := l } g a w s x/x)^q := by
  rw [envelope_eq,envelope_eq]
  have hf := zero_le_one.trans (factor_one (g:=g) (x:=x) hh hw hs)
  exact Real.rpow_le_rpow (div_nonneg (mul_nonneg hk hf) hx.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl hf) hx.le) hq.le

/-- The least multiplier is at most the one needed before the cutoff. -/
lemma bounded (hh : h.Valid) (hq : 0 < q) (hK : 1 ≤ K)
    (early : ∀ t : Time, 1 ≤ (t:ℝ) → (t:ℝ) ≤ Y → ∀ w : ℝ, |w| < a → ∀ z : ℤ,
      ∀ x : ℝ, 0 < x → P.real {ω | x < |scoreError P N M t w z ω|} ≤ (K/x)^q)
    (late : ∀ k ∈ usable P N M h a q, ∀ t : Time, 1 ≤ (t:ℝ) → Y ≤ (t:ℝ) →
      ∀ w : ℝ, |w| < a → ∀ z : ℤ, ∀ x : ℝ, 0 < x →
        P.real {ω | x < |scoreError P N M t w z ω|} ≤
          (envelope { h with K := k } (velocity P N (marks ∘ M)) a w t x/2/x)^q)
    (hn : (usable P N M h a q).Nonempty) : K ∈ usable P N M h a q := by
  have hk := least_usable hq hn
  set k := sInf (usable P N M h a q)
  have h₁ : 1 ≤ k := hk.1.1
  have hm : max K (k/2) ∈ usable P N M h a q := by
    refine ⟨hK.trans (le_max_left _ _),fun t ht w hw z x hx => ?_⟩
    rcases le_total (t:ℝ) Y with hy|hy
    · refine (early t ht hy w hw z x hx).trans (le_trans ?_
        (widen hh hw ht hx hq (zero_le_one.trans hK) (le_max_left _ _)))
      rw [envelope_eq]
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (factor_one hh hw ht)) hx.le) hq.le
    · refine (late k hk.1 t ht hy w hw z x hx).trans (le_trans (le_of_eq ?_)
        (widen hh hw ht hx hq (by positivity) (le_max_right _ _)))
      rw [envelope_eq,envelope_eq]
      ring_nf
  have hc : k ≤ K := (le_max_iff.mp (hk.2 hm)).resolve_right (by linarith only [h₁])
  exact ⟨hK,fun t ht w hw z x hx => (hk.1.2 t ht w hw z x hx).trans
    (widen hh hw ht hx hq (by positivity) hc)⟩

end ChordSaving

end TetrominoDeposition.Cell
