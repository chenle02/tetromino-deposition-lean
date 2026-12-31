/-
Le Chen. Width and the two fixed-count variance rows. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedTable.Target
public import TetrominoDeposition.Ring.PoissonEstimates.Small

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring.FixedTable

open Crossover

private lemma widen {k K a A Z z : ℝ} (h : bounds a A Z z) (hl : k ≤ a)
    (hu : A ≤ K) (hz : 0 ≤ z) : bounds k K Z z :=
  ⟨(mul_le_mul_of_nonneg_right hl hz).trans h.1, h.2.trans (mul_le_mul_of_nonneg_right hu hz)⟩

/-- Subtract the variance of the spatial mean at small times and use
the separated columns at larger times. Both rows apply at the match. -/
lemma rows {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Surface L}
    {B : ℝ → ℝ} {T t ε a A c C k K : ℝ}
    (hT : 0 < T) (ht : 0 ≤ t) (hε : ε ≤ 1) (ha : 0 < a) (hc : 0 < c)
    (hle : k ≤ a/2) (hlw : k ≤ c) (hue : A ≤ K) (huw : C ≤ K)
    (hs : Statistics P H)
    (hearly : t ≤ T → bounds a A (variance (fun ω => H ω 0) P) ((B t)^2) ∧
      bounds a A (variance (mean ∘ H) P) (((B t)^2)^2 / (L:ℝ)))
    (hlate : T ≤ t → bounds a A (variance (fun ω => H ω 0) P) ((L:ℝ)*t/T) ∧
      bounds a A (variance (mean ∘ H) P) ((L:ℝ)*t/T))
    (hw : t ≤ T → (B t)^2 ≤ (L:ℝ))
    (hsmall : t ≤ T → t ≤ ε*T → A*(B t)^2 ≤ a/2*(L:ℝ))
    (hwide : ε*T ≤ t → bounds c C (∫ ω, widthSq (H ω) ∂P) (L:ℝ)) :
    ScaleTable P H B T t k K := by
  have hk := hle.trans (half_le_self ha.le)
  refine ⟨hs.2.2.2.2.1, hs.2.2.1 0, hs.2.2.2.1, ?_, ?_⟩
  · intro h
    obtain ⟨hv,hu⟩ := hearly h
    have hV := widen hv hk hue (sq_nonneg _)
    refine ⟨⟨?_,?_⟩, hV, widen hu hk hue (by positivity)⟩
    · rcases le_total t (ε*T) with hh|hh
      · exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans
          (PoissonEstimates.subtract_width (Nat.cast_pos.mpr (NeZero.pos L))
            (sq_nonneg (B t)) hv hu hs.2.2.2.2.2 (hsmall h hh))
      · exact (mul_le_mul_of_nonneg_right hlw (sq_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left (hw h) hc.le).trans (hwide hh).1)
    · exact (le_add_of_nonneg_right (variance_nonneg (mean ∘ H) P)).trans
        (hs.2.2.2.2.2.symm.le.trans hV.2)
  · intro h
    obtain ⟨hv,hu⟩ := hlate h
    have hD := hwide ((mul_le_of_le_one_left hT.le hε).trans h)
    exact ⟨widen hD hlw huw (by positivity), widen hv hk hue (by positivity),
      widen hu hk hue (by positivity)⟩

end TetrominoDeposition.Ring.FixedTable
