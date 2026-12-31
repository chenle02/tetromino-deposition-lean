/-
Le Chen. The proof of `WeightsSupply`, the assembly of E:mix-39 in
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.WeightsSupplyTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- A list allowed with a small exponent is allowed with a larger one. -/
lemma allowed_mono {l : Ordered.Offers} {n W a a' : ℝ} (hn : 1 ≤ n) (hW : 0 ≤ W) (ha : a ≤ a')
    (h : l.allowed n W a) : l.allowed n W a' := by
  refine ⟨h.1, fun i => ⟨(h.2 i).1, le_trans ?_ (h.2 i).2.1, (h.2 i).2.2.trans ?_⟩⟩
  · have := Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg ha)
    gcongr
  · have := Real.rpow_le_rpow_of_exponent_le hn ha
    gcongr

/-- **D12.** E:mix-39: the determinant, the late cuts and the mean weights give one set of constants
for the price and meeting weights. The exponent is the least of the three. -/
theorem weightsSupply.{v} : WeightsSupply.{v} := by
  intro d m y
  obtain ⟨ζ, a₁, e, Ce, n₁, hζ, hζ', ha₁, he, hCe, D⟩ := d
  obtain ⟨a₂, b, Cl, n₂, ha₂, hb, hCl, Y⟩ := y ζ hζ hζ'
  obtain ⟨a₃, ha₃, M⟩ := m ζ hζ hζ'
  obtain ⟨Cm, n₃, hCm, M⟩ := M (b/2) (by positivity)
  refine ⟨ζ, min a₁ (min a₂ a₃), e, b, Ce, Cl, Cm, max 1 (max n₁ (max n₂ n₃)), hζ,
    lt_min ha₁ (lt_min ha₂ ha₃), he, hb, hCe, hCl, hCm, le_max_left _ _, ?_⟩
  intro S _ X good hg n A hn hA l h hl hh
  simp only [max_le_iff] at hn
  obtain ⟨n1, h1, h2, h3⟩ := hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n1
  have W := sq_nonneg A
  have l1 := min_le_left a₁ (min a₂ a₃)
  have l2 := (min_le_right a₁ (min a₂ a₃)).trans (min_le_left a₂ a₃)
  have l3 := (min_le_right a₁ (min a₂ a₃)).trans (min_le_right a₂ a₃)
  have q := Y S X good hg n A h2 hA l (allowed_mono n1 W l2 hl)
  exact ⟨D S X good hg n A h1 hA l h (allowed_mono n1 W l1 hl) (allowed_mono n1 W l1 hh), q.1, q.2,
    M S X good hg n A h3 hA l (allowed_mono n1 W l3 hl)⟩

end TetrominoDeposition.Mix
