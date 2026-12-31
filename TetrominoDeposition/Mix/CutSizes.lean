/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii: the first size n. All comparisons of
powers of n that the assembly uses hold from one size on, which depends on the exponents only.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCutsTarget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Mix

/-- The comparisons of sizes. The numbers m, M and H are first ages and a constant of the tail, and
c n^q bounds the scale from below. -/
structure LargeSize (ρ q c m H : ℝ) (n : ℕ) : Prop where
  three : 3 ≤ n
  ages : m ≤ (n:ℝ) ^ (1 - ρ/2)
  room : 22 * (n:ℝ) ^ (1 - ρ/4) ≤ (n:ℝ) ^ (1 - ρ/8)
  slack : Real.log (2 + n) ^ 4 ≤ c * ((n:ℝ) ^ (1 - ρ/2)) ^ q
  tail : H ≤ n

theorem large_size {ρ q c : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/2) (hq : 0 < q) (hc : 0 < c) (m H : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → LargeSize ρ q c m H n := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := ((tendsto_rpow_atTop (show 0 < 1 - ρ/2 by linarith)).comp hn).eventually_ge_atTop m
  have h2 := ((tendsto_rpow_atTop (show 0 < ρ/8 by linarith)).comp hn).eventually_ge_atTop 22
  have hk : 0 < (1 - ρ/2) * q := mul_pos (by linarith) hq
  have hn2 : Tendsto (fun n : ℕ => (2:ℝ) + n) atTop atTop := tendsto_atTop_add_const_left _ _ hn
  have ho := ((isLittleO_log_rpow_rpow_atTop (4:ℝ) hk).comp_tendsto hn2).bound
    (show 0 < c / 2 ^ ((1 - ρ/2) * q) by positivity)
  obtain ⟨n₀,h⟩ := eventually_atTop.mp (h1.and (h2.and (ho.and
    ((hn.eventually_ge_atTop H).and (eventually_ge_atTop 3)))))
  refine ⟨n₀,fun n hnn => ?_⟩
  obtain ⟨a1,a2,a3,a4,a5⟩ := h n hnn
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast a5
  have h0 : (0:ℝ) < n := by linarith
  refine ⟨a5,a1,?_,?_,a4⟩
  · have e : (n:ℝ) ^ (1 - ρ/8) = (n:ℝ) ^ (ρ/8) * (n:ℝ) ^ (1 - ρ/4) := by
      rw [← Real.rpow_add h0]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right a2 (Real.rpow_nonneg h0.le _)
  · have hl : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
    have a3' : Real.log (2 + n) ^ (4:ℝ) ≤
        c / 2 ^ ((1 - ρ/2) * q) * (2 + (n:ℝ)) ^ ((1 - ρ/2) * q) := by
      have := a3
      simp only [Function.comp_apply,Real.norm_eq_abs] at this
      rwa [abs_of_nonneg (Real.rpow_nonneg hl _),abs_of_nonneg (by positivity)] at this
    rw [show Real.log (2 + n) ^ 4 = Real.log (2 + n) ^ (4:ℝ) by norm_cast,← Real.rpow_mul h0.le]
    refine a3'.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← Real.mul_rpow h0.le (by norm_num)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hk.le

/-- All starts are within 8 n² of zero, since one of them is zero. -/
lemma lists_near {n W g : ℝ} {l : Ordered.Offers} (hn : 1 ≤ n) (hg : g ≤ 1) (hW : W ≤ n)
    (h : CutLists 4 (1/4) n W g l) (hW0 : 0 ≤ W) :
    (∀ k, |(l.site k:ℝ)| ≤ 4 * n ^ 2) ∧ |(l.j:ℝ)| ≤ 4 * n ^ 2 := by
  have hb : 4 * n ^ g * W ≤ 4 * n ^ 2 := by
    have h1 : n ^ g ≤ n := (Real.rpow_le_rpow_of_exponent_le hn hg).trans_eq (Real.rpow_one n)
    have := mul_le_mul h1 hW hW0 (by linarith)
    nlinarith
  have hd (k) : 0 < (l.j:ℝ) - l.site k ∧ (l.j:ℝ) - l.site k ≤ 4 * n ^ 2 :=
    ⟨sub_pos.mpr (by exact_mod_cast (h.2 k).1),(h.2 k).2.2.trans hb⟩
  rcases h.1 with hj | ⟨i,hi⟩
  · have hj' : (l.j:ℝ) = 0 := by exact_mod_cast hj
    refine ⟨fun k => ?_,by rw [hj',abs_zero]; positivity⟩
    have := hd k
    rw [hj'] at this
    exact abs_le.mpr ⟨by linarith,by nlinarith [sq_nonneg n]⟩
  · have hi' : (l.site i:ℝ) = 0 := by exact_mod_cast hi
    have hj := hd i
    rw [hi',sub_zero] at hj
    exact ⟨fun k => abs_le.mpr ⟨by linarith [(hd k).2],by linarith [(hd k).1]⟩,
      abs_le.mpr ⟨by linarith,hj.2⟩⟩

end TetrominoDeposition.Mix
