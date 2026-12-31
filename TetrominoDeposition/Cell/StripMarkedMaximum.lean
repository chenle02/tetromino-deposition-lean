/-
Le Chen. Apply the list estimate on each fresh product. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripMarkedMean
public import TetrominoDeposition.Cell.StripMaximumClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripMarked

def budget (n L K : ℕ) (A S : ℝ) : Prop :=
  ∀ (Λ : Measure (Fin n → Film)) [IsProbabilityMeasure Λ]
    (Y : Fin n → ℤ → (Fin n → Film) → ℝ),
    iIndepFun (fun k g i => Y k i g) Λ →
    (∀ k i, Measurable (Y k i) ∧ (∀ᵐ g ∂Λ, |Y k i g| ≤ 4*(A^2*S)) ∧
      (∫ g, Y k i g ^ 2 ∂Λ) ≤ 4*(A^2*S)^2 / (2*(L:ℝ)+1)) →
    (∫ g, (markLength (stripMark Y A S) K ⌊2*(n:ℝ)*A^100⌋₊ g:ℝ) ∂Λ) ≤
      2*n*A^(-(65:ℝ))

lemma budgets : ∀ᶠ H : ℝ in atTop,
    let A := base H
    1 ≤ A ∧ ∀ (n L K : ℕ) (S : ℝ), (n:ℝ) = A^2000 → 0 < S →
      A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ (periodRatio H)^10 → budget n L K A S := by
  filter_upwards [stripMaximum.{0} 2 (by norm_num),eventually_ge_atTop (0:ℝ)] with H h hH A
  have ha : 1 ≤ A := Real.one_le_rpow (by norm_num) hH
  refine ⟨ha,?_⟩
  intro n L K S hn hs hl hk Λ _ Y hi hy
  have hd := Nat.floor_le (show 0 ≤ 2*(n:ℝ)*A^100 by positivity)
  exact (h n L K _ S hn hs hl hk hd _ Λ Y hi hy).2.2.2

lemma section_bound {n L K : ℕ} {A S : ℝ} (hb : budget n L K A S)
    {ρ : Measure Film} {Λ : Measure (Fin n → Film)} [IsProbabilityMeasure Λ]
    {D : Fin n → ℤ → Film → ℝ} {X : Film × (Fin n → Film) → Film}
    {Y : Film → Fin n → ℤ → (Fin n → Film) → ℝ}
    (he : ∀ᵐ p ∂ρ.prod Λ, ∀ k i, D k i (X p) = Y p.1 k i p.2)
    (hi : ∀ f, iIndepFun (fun k g i => Y f k i g) Λ)
    (hy : ∀ᵐ f ∂ρ, ∀ k i, Measurable (Y f k i) ∧ (∀ᵐ g ∂Λ, |Y f k i g| ≤ 4*(A^2*S)) ∧
      (∫ g, Y f k i g ^ 2 ∂Λ) ≤ 4*(A^2*S)^2 / (2*(L:ℝ)+1)) :
    ∀ᵐ f ∂ρ, (∫ g, (markLength (stripMark D A S) K ⌊2*(n:ℝ)*A^100⌋₊ (X (f,g)):ℝ) ∂Λ) ≤
      2*n*A^(-(65:ℝ)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod he,hy] with f hf h
  refine (integral_congr_ae ?_).trans_le (hb Λ (Y f) (hi f) h)
  filter_upwards [hf] with g hg
  exact congrArg Nat.cast (length_eq hg _ _)

end StripMarked

end TetrominoDeposition.Cell
