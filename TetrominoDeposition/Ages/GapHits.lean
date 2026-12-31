/-
Le Chen. Uniformly separated record horizons for the lower speed gap. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapHitsGrowth
public import TetrominoDeposition.Ages.GapHitsFirst
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

universe v

private lemma gap_hits_step {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {K A R cap ζ d L t T : ℝ} (hb : X.FlatRatios cap ζ A d K) (hζ : 0 < ζ)
    (hK : 0 < K) (hA : 1 < A) (hKA : K*A < R) (ht : 1 ≤ t) (htT : t ≤ T)
    (hL : 0 < L) (he : X.envelope 0 (1/8) t / t^((1:ℝ)/8) = L)
    (he' : X.envelope 0 (1/8) T / T^((1:ℝ)/8) = L*R) :
    A*t ≤ T ∧ R*X.envelope 0 (1/8) t ≤ X.envelope 0 (1/8) T := by
  have ht' := zero_lt_one.trans_le ht
  have hR := (mul_pos hK (zero_lt_one.trans hA)).trans hKA
  have htp := Real.rpow_pos_of_pos ht' ((1:ℝ)/8)
  have h₁ := (div_eq_iff htp.ne').mp he
  have h₂ := (div_eq_iff (Real.rpow_pos_of_pos (ht'.trans_le htT) _).ne').mp he'
  have hE : 0 < X.envelope 0 (1/8) t := h₁.symm ▸ mul_pos hL htp
  have hstep : R*X.envelope 0 (1/8) t ≤ X.envelope 0 (1/8) T := by
    rw [h₁,h₂,← mul_assoc,mul_comm R L]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht'.le htT (by norm_num))
      (mul_pos hL hR).le
  refine ⟨(le_div_iff₀ ht').mp (le_of_mul_le_mul_left ?_ hK),hstep⟩
  have hu := (hb t ht T htT).2.1
  have hp := Real.rpow_le_rpow_of_exponent_le ((one_le_div ht').mpr htT)
    (show 1-ζ ≤ 1 by linarith only [hζ])
  rw [Real.rpow_one] at hp
  exact (hKA.le.trans ((le_div_iff₀ hE).mpr hstep)).trans
    (hu.trans (mul_le_mul_of_nonneg_left hp hK.le))

lemma gap_hits {C c t₀ K A R : ℝ} (hC : 0 < C) (hc : 0 < c) (ht₀ : 1 ≤ t₀)
    (hK : 0 < K) (hA : 1 < A) (hR : 1 < R) (hKA : K*A < R)
    (a b cap ζ d : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 1 < M ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω},
      X.ScoreBounds a b C → X.InitialGrowth c t₀ → X.FlatRatios cap ζ A d K → 0 < ζ →
      ∃ T : ℕ → ℝ, ∀ i : ℕ, 1 ≤ T i ∧ T i ≤ M^(i+1) ∧ A*T i ≤ T (i+1) ∧
        X.envelope 0 (1/8) (T i) = 1+X.fluct (T i) 0 ∧
        R*X.envelope 0 (1/8) (T i) ≤ X.envelope 0 (1/8) (T (i+1)) ∧
        X.envelope 0 (1/8) (T i)/(T i)^((1:ℝ)/8) = (2+C)*R^i := by
  obtain ⟨M,hM,hg⟩ := gap_hits_growth.{v} hC hc ht₀ hR
  refine ⟨M,hM,?_⟩
  intro Ω _ X hs hi hb hζ
  let L (i : ℕ) := (2+C)*R^i
  have hL (i : ℕ) : 2+C ≤ L i := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR.le)
  have hpos (i : ℕ) : 0 < L i := lt_of_lt_of_le (by positivity) (hL i)
  have hsucc (i : ℕ) : L (i+1) = L i*R := by
    unfold L
    rw [pow_succ,mul_assoc]
  choose T hT he hl using fun i => gap_hits_first hs ha (one_le_pow₀ hM.le) (hL i) (hg hi i)
  have hrec (i : ℕ) := gap_hits_envelope hs ha (hT i).1 (he i) (hl i)
  have hnorm (i : ℕ) : X.envelope 0 (1/8) (T i)/(T i)^((1:ℝ)/8) = L i := by
    rw [hrec i,he i]
  refine ⟨T,fun i => ?_⟩
  have hle : T i ≤ T (i+1) := by
    by_contra! ht
    have hlt : L i < L (i+1) := (lt_mul_of_one_lt_right (hpos i) hR).trans_eq (hsucc i).symm
    exact hlt.not_ge ((he (i+1)).symm.le.trans (hl i _ ⟨(hT (i+1)).1,ht.le⟩))
  have hstep := gap_hits_step hb hζ hK hA hKA (hT i).1 hle (hpos i) (hnorm i)
    ((hnorm (i+1)).trans (hsucc i))
  exact ⟨(hT i).1,(hT i).2,hstep.1,hrec i,hstep.2,hnorm i⟩

end TetrominoDeposition.Ages.Diagram
