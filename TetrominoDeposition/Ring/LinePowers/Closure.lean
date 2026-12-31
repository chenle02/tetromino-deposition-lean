/-
Le Chen. Line powers for both count noise and the crossover substitution.
-/
module

public import TetrominoDeposition.Ring.LinePowers.Comparison

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open LinePowers

theorem linePowers.{u} : LinePowers.{u} := by
  intro α B input
  obtain ⟨Ω, m, P, hp, N, M, H, hm, hf, ⟨c, C, s, hc, hC, hs, cmp⟩,
    a, A, r, ha, hA, _, pow⟩ := input
  have hs' : 1 ≤ max s r := hs.trans (le_max_left _ _)
  constructor
  · refine ⟨Ω, m, P, hp, N, M, H, hm, hf, ⟨c, C, s, hc, hC, hs, cmp⟩,
      1/6, a, max s r, by norm_num, ha, hs', ?_⟩
    intro t ht
    rw [show (1/2 + 1/6 : ℝ) = 2/3 by norm_num]
    exact (pow t ((le_max_right _ _).trans ht)).1
  · let k := a/C
    let K := A/c
    have hk : 0 < k := div_pos ha hC
    have hK : 0 < K := div_pos hA hc
    refine ⟨max s r, min 1 (min k (Real.sqrt k)), max 1 (max K (Real.sqrt K)), hs',
      lt_min one_pos (lt_min hk (Real.sqrt_pos.2 hk)),
      (min_le_left _ _).trans (le_max_left _ _), ?_⟩
    intro t ht
    have ht' : 0 < t := one_pos.trans_le (hs'.trans ht)
    obtain ⟨ts, tr⟩ := max_le_iff.mp ht
    have h := compare_scales hc hC (cmp t ts).2 (pow t tr)
    constructor
    · exact widen (Real.rpow_nonneg ht'.le _) h
        ((min_le_right _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))
    · intro hb
      exact widen (Real.rpow_nonneg ht'.le _) (positive_branch ht' hb hk hK h)
        ((min_le_right _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))

end TetrominoDeposition.Ring
