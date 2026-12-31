/-
Le Chen. Per-child loss after retaining the central strips. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

lemma single {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {T s l : Time} {b : Bool} {m z q r u ν B R π D S C₀ A S₁ w₁ w₀ : ℝ}
    {j n W K : ℕ} {v : ℝ → ℝ} {p : SlideList}
    {C : ℝ} {L : ℕ} {w I U : Film → ℝ} {Z : Counts × Bits → ℝ}
    (hC : 1 ≤ C) (hd : D ≤ C) (hR : 1 ≤ R) (hπ : 0 ≤ π)
    (hb : 0 ≤ B) (hB : B ≤ 2*S) (hc : MarkedClocks α ρ frames flags) (ht : (j:Time)*s = T) (hs : (n:Time)*l = s)
    (i : Fin j) (k : Fin n) (hW : 0 < W)
    (hw : R^4*w₀ < (K:ℝ)*W) (hw₀ : 0 ≤ w₀)
    {F : Set Film} (hf : MeasurableSet F)
    (hm : ρ.real F ≤ R^(-(12000:ℝ))*π)
    (hr : ∀ f ∉ F, partitionControl (frames f) (marks (flags f)) v r u ν C₀ A R S₁ w₁ w₀ T l (j*n)) :
    let a := (i.val:Time)*s + (k.val:Time)*l
    endsBy p l →
    (∃ H : Finset Time, ∀ x ∈ Ioc 0 l, x ∉ H →
      kickAt p x = ⌊-ν*((T:ℝ)-a)+ν*x⌋) →
    childChanges ρ α T a l u b m z q B R π D S →
    Measurable w → (∀ f, w f = 0 ∨ w f = 1) → w =ᵐ[ρ] I →
    (∀ f g, w (refreshChild a l p f g) = w f) →
    Measurable Z → (∀ᵐ f ∂ρ, |Z (frames f,flags f)| ≤ 2*B) →
    Centered ρ a l p W L Z U →
    (∫ f, Z (frames f,flags f) ^ 2 ∂ρ) ≤ C*π*B^2 →
    let G := rampTail b m z q ∘ recordScore T u ∘ tape
    |pairing ρ G (I * U) - ∑ x ∈ shifts K, pairing ρ G (w * filmDiff ρ a l p W L Z x)| ≤
      omitted C R S π := by
  intro a hp hx hch hwm hwb hi hi' hz hZ hu he G
  have h := read hc T u b m z q K hp hW hb hwm hwb hi hi' hz hZ hu
  exact pairing_bound hC hd hR hπ hb hB hm (integral_nonneg fun _ => sq_nonneg _) h he
    (change_bound hc ht hs i k hW hw hw₀ hf hr hp hx hch)

end StripDivision

end TetrominoDeposition.Cell
