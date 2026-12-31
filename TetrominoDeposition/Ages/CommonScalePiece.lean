/-
Le Chen. Uniform inactivity of the cap on short divisions of a horizon. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FractionScale
public import TetrominoDeposition.Ages.TerminalScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

private lemma common_scale_size {L C δ T j : ℝ} (hC : 0 < C) (hL : 1 ≤ L)
    (hδ : 0 < δ) (hT : 1 ≤ T) (hq : L*(1+C)/δ < T^((1:ℝ)/4))
    (hj : 0 < j) (hjq : j ≤ T^((1:ℝ)/4)) :
    L*((1+C)*Real.sqrt T) < T/j*δ := by
  let q := T^((1:ℝ)/4)
  have ht := zero_lt_one.trans_le hT
  have hp : 0 < q := Real.rpow_pos_of_pos ht _
  have hqq : q*q = Real.sqrt T := by
    unfold q
    rw [← Real.rpow_add ht,show (1:ℝ)/4+1/4 = 1/2 by ring,Real.sqrt_eq_rpow]
  have h₁ : L*(1+C) < q*δ := (div_lt_iff₀ hδ).mp hq
  have hL' := zero_lt_one.trans_le hL
  rw [div_mul_eq_mul_div,lt_div_iff₀ hj]
  calc
    _ ≤ L*((1+C)*Real.sqrt T)*q := mul_le_mul_of_nonneg_left hjq (by positivity)
    _ = (L*(1+C))*(Real.sqrt T*q) := by ring
    _ < q*δ*(Real.sqrt T*q) := mul_lt_mul_of_pos_right h₁ (by positivity)
    _ = δ*(Real.sqrt T*(q*q)) := by ring
    _ = T*δ := by rw [hqq,← sq,Real.sq_sqrt ht.le,mul_comm]

lemma common_scale_piece {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {a c C γ M L cap δ θ T u P : ℝ} (hC : 0 < C) (hL : 1 ≤ L) (hc : 0 < cap)
    (hδ : 0 < δ) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hT : 1 ≤ T)
    (hq : L*(1+C)/δ < T^((1:ℝ)/4)) (hs : X.ScoreBounds a c C)
    (hv : X.SpeedInput a γ M) (hu : |u| ≤ a) (hcur : δ ≤ X.curvature u cap)
    (hP : 1 ≤ P) (hPL : P ≤ L) {j : ℕ} (hj : 1 ≤ j) (hjq : (j:ℝ) ≤ T^((1:ℝ)/4)) :
    1 ≤ T/j ∧ X.localSlope u θ cap T P (T/j) < cap ∧
      X.width u θ cap T ≤ j*X.localWidth u θ cap T P (T/j) ∧
      X.budget u θ T P (T/j) ≤ L*X.envelope u θ T := by
  have hj' : (j:ℝ) ≤ T := hjq.trans
    ((Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq
      (Real.rpow_one _))
  have ht : T ∈ Icc 1 T := ⟨hT,le_rfl⟩
  obtain ⟨hjt,_,hr,hwidth,_⟩ := fraction_scales hs hv hu hc hθ hP ht hj hj'
  have hterm := terminal_scale (θ := θ) hs hv hu hc hT hP hPL
  have hd : X.budget u θ T P (T/j) ≤ L*X.envelope u θ T := by
    rw [hr]
    exact (div_le_self (budget_pos (θ := θ) hs hu hP ht).le
      (Real.one_le_rpow (by exact_mod_cast hj) hθ.1.le)).trans hterm.1.2
  refine ⟨hjt.1,?_,hterm.2.2.1.trans hwidth,hd⟩
  have hcut : X.localSlope u θ cap T P (T/j) ∈
      X.feasible u cap (T/j) (X.budget u θ T P (T/j)) :=
    (local_scales (θ := θ) hs hv hu hc hP hjt).2.2.1.1
  refine lt_of_le_of_ne hcut.1.2 fun he => ?_
  have hcur' := hcut.2
  rw [he] at hcur'
  have hsize := common_scale_size hC hL hδ hT hq (Nat.cast_pos.mpr hj) hjq
  exact hsize.not_ge ((mul_le_mul_of_nonneg_left hcur (zero_le_one.trans hjt.1)).trans
    (hcur'.trans (hd.trans
      (mul_le_mul_of_nonneg_left (envelope_upper hs hu hT hθ.2) (zero_le_one.trans hL)))))

end TetrominoDeposition.Ages.Diagram
