/-
Le Chen. Conditional replacement of one full block at the rounded scales. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.BlockComparison
public import TetrominoDeposition.Gaussian.BlockScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

/-- Conditional on the profile, mixed and squares estimates. Constants
and the threshold are uniform over the two sides of the offer list. -/
theorem conditionalBlockReplacement : ConditionalBlockReplacement := by
  intro μ _ δ D hδ hd _ hp hmix hsq β hb hu
  obtain ⟨C,hC,hw⟩ := wave_bound hp
  obtain ⟨K,hK,ha⟩ := anchor_bound hp hmix
  obtain ⟨Q,n₁,hQ,hq⟩ := hsq β hb hu
  obtain ⟨n₂,hn₂,hs⟩ := block_scale hδ hd hb hu
  have hg := thirdAbs_nonneg D
  refine ⟨10*K + 3*(1+C+C) + (1+Q) + thirdAbs D,max n₁ n₂,by positivity,
    hn₂.trans (le_max_right _ _),?_⟩
  intro n hn
  let l := ⌊(n:ℝ) ^ (1-β) + 1/2⌋₊
  let h := (l:ℝ) / n
  let m := ⌈h ^ (-(1:ℝ)/2)⌉₊
  let τ := (n:ℝ) ^ (-β/300)
  have hn' := hn₂.trans ((le_max_right n₁ n₂).trans hn)
  obtain ⟨hl,hm,hfit,hh,ht,htu,hr,hsmall,hdec,hfive⟩ :=
    hs n ((le_max_right n₁ n₂).trans hn)
  obtain ⟨hi,he⟩ := (hq n ((le_max_left n₁ n₂).trans hn)).2.2 0
  have hln : l ≤ n := le_trans (Nat.le_mul_of_pos_left l hm) hfit
  have hk : 2 * (K * ((5*(n:ℝ))^(1-δ)/n)) / h ≤ 10*K*(h*τ) := by
    rw [div_le_iff₀ hh]
    have hu' : (5*(n:ℝ))^(1-δ)/n ≤ 5 * (h^2*τ) :=
      hfive.trans (mul_le_mul_of_nonneg_left hdec (by norm_num))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' hK.le)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  dsimp only
  intro I hI hsub f c
  refine block_comparison hp hw hn' hl hm hh ht htu hr hI f c ?_ hk hi
    (he.trans (mul_le_mul_of_nonneg_left hsmall hQ.le))
  intro j hj
  have hjn : j*l ≤ n := (Nat.mul_le_mul_right l hj.le).trans hfit
  exact ha n l hn' hl hln ((j*l:ℕ):ℤ) (Nat.cast_nonneg _) (by exact_mod_cast hjn) I hI hsub

end TetrominoDeposition.Gaussian
