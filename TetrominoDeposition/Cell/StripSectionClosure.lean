/-
Le Chen. One common exterior event for the weighted strip estimates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripSectionTarget
public import TetrominoDeposition.Cell.StripAgreementClosure
public import TetrominoDeposition.Cell.StripRampClosure
public import TetrominoDeposition.Cell.StripFilmClosure
public import TetrominoDeposition.Cell.StripMedianCompare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

theorem stripSection : StripSection := by
  intro T a l ν hT c
  obtain ⟨v, K, hv, hk, agrees⟩ := stripAgreement T a l ν hT
  refine ⟨v, K, hv, hk, ?_⟩
  intro α ρ _ hc μ u side m z q
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hi : iIndepFun wholeRow μ := film_rows_indep hc
  obtain ⟨_, sec, _, _, _, _, ready⟩ := stripRefresh α ρ hc a l v
  obtain ⟨_, meas, _, _, _, moment⟩ :=
    ((stripRamp T u side m z q).2.2 α ρ hc).2 a l v
  -- Intersect over the strips before introducing the real parameters and V.
  have allStrips := ae_all_iff.mpr fun W : {n : ℕ // 0 < n} =>
    ae_all_iff.mpr fun i : ℤ => agrees α ρ hc W.val W.property i
  filter_upwards [ready, moment, allStrips] with f hf hm ha
  intro R G
  refine ⟨meas f, hm.1, ?_⟩
  intro W i B V hw hB hV hb S F E D H
  obtain ⟨hE, _, _, _, _, _, _, _, _, estimate⟩ :=
    (stripFilm α ρ hc).2 T a (a+l) ν u W i B hw hB R (sec f) hf
      (ha ⟨W, hw⟩ i) side m z q G V (meas f) hm.1 hm.2 hV hb
  have hd : Measurable D := stripDiff_meas μ W hV i
  have bound : ∀ᵐ x ∂μ, |D x| ≤ 4*B := stripDiff_bound hi W hb i
  have hH : Integrable H (μ.prod μ) := (rowLower_compare hi S (meas f) hm.1 B).2.1
  exact ⟨hE, hd, (row_mem hd bound).integrable one_le_two, bound, hH, estimate⟩

end TetrominoDeposition.Cell
