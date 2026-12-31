/-
Le Chen. A uniform upper tail for large normalized scores on long intervals. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FineScoreChain
public import TetrominoDeposition.Ages.FractionScale
public import TetrominoDeposition.Ages.FractionDecay
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma fine_score {k K θ cap Q b : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hc : 0 < cap) (hb : 0 < b) (hQ : 1 ≤ Q)
    (a c C γ M : ℝ) :
    ∃ U Z : ℝ, 1 ≤ U ∧ 1 ≤ Z ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u T P r : ℝ}, LineInput.{v} → X.KernelInput → X.ScoreBounds a c C →
      X.SpeedInput a γ M → |u| ≤ a → 1 ≤ P → r ∈ Icc 1 T → U ≤ r →
      X.Admissible u θ cap T P → X.OneHorizon k K u θ cap T → ∀ z : ℝ, Z ≤ z →
      ∀ F : Finset ℤ, (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ Q*X.localWidth u θ cap T P r) →
      X.law.real {ω | ∃ y ∈ F, z*(b*X.budget u θ T P r) <
        X.score 0 r u y ω - X.mean r u} ≤ Real.exp (-z) := by
  obtain ⟨N,hN,hfull⟩ := spread_full.{v} hk hK
  obtain ⟨n,hn,hb'⟩ := ((eventually_ge_atTop 1).and (fraction_increase hθ.1 (8*N/b))).exists
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨m,hm⟩ := exists_nat_ge (Q*n)
  have hm' : 1 ≤ m := by
    exact_mod_cast (one_le_mul_of_one_le_of_one_le hQ hn').trans hm
  let Z := max 1 (max (2/b) ((m:ℝ)*chainCost^n))
  refine ⟨n,Z,hn',le_max_left _ _,?_⟩
  intro Ω _ X u T P r h hker hs hv hu hP hr hU ha hH z hz F hF
  obtain ⟨hp,_,he,hw,_⟩ := fraction_scales hs hv hu hc hθ hP hr hn hU
  have hp₀ := zero_le_one.trans hp.1
  have hlocal := hH P hP _ hp
  obtain ⟨ξ,_,ht⟩ := (hlocal.2.2.2.2.2 ha).1
  have hd := budget_pos (θ := θ) hs hu hP hp
  have hD := budget_pos (θ := θ) hs hu hP hr
  have hf := hfull hker ht hp₀ hlocal.1 hd ⟨hp₀,le_rfl⟩
  obtain ⟨hz₀,hz₁,hz₂⟩ := (show 1 ≤ z ∧ 2/b ≤ z ∧ (m:ℝ)*chainCost^n ≤ z from
    by simpa only [Z,max_le_iff] using hz)
  refine fine_score_chain h hker hf hn hm' (zero_le_one.trans hr.1) hlocal.1
    (mul_pos (Nat.cast_pos.mpr hN) hd) hD (fine_score_deficit hs hu hr ha)
    ?_ hz₀ ((div_le_iff₀ hb).mp hz₁) hz₂ F ?_
  · rw [he,← mul_assoc,← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos
      (zero_lt_one.trans_le hn') θ)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hb') hD.le]
  intro i hi j hj
  refine (hF i hi j hj).trans ((mul_le_mul_of_nonneg_left hw (zero_le_one.trans hQ)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul hm
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hd.le (by exact_mod_cast hN)) hlocal.1.le)
    (div_pos hd hlocal.1).le (Nat.cast_nonneg _)

end TetrominoDeposition.Ages.Diagram
