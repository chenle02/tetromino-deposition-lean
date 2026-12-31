/-
Le Chen. Positive association over a finite cover independent of the duration. Book, Chapter
15 (E:fixed-shortfall).
-/
module

public import TetrominoDeposition.Cell.ScaleShortfallBlock
public import TetrominoDeposition.Cell.ShortfallProduct

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace ScaleShortfall

open Shortfall (indices cover_index)

lemma product {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (hm : MarkedClocks α P N M)
    {t : Time} {v b δ η A ρ : ℝ} (hb : 2 ≤ b) (hA : 1 ≤ A) (hρ : 0 < ρ)
    (hl : ∀ z : ℤ, ρ ≤ P.real {ω | fieldOf (N ω) (M ω) ∈ block t v b δ η z}) :
    ρ ^ (indices 1 A).card ≤ P.real (shortfallGoodSet N M v b δ η t A) := by
  let n := ⌊1 * b^2⌋₊
  obtain ⟨hn, hu, hlen⟩ := Shortfall.size zero_lt_one (show 1 ≤ b by linarith)
    (show 2 / 1 ≤ b by simpa using hb)
  let E := fun j : ↥(indices 1 A) => block t v b δ η (j.val * n)
  have hs := (association α Ω P N M hm).2 _ false E
    (fun _ => block_meas _ _ _ _ _ _) (fun _ => block_down hm _ _ _ _ _ _)
  refine le_trans ?_ (hs.trans (real_event_le ?_))
  · rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hρ.le) (fun j _ => hl (j.val * n))
  filter_upwards [regular_ae hm.1] with ω hω
  intro h x y q hy hw
  have hi : y ∈ Ring.exitStarts 0 (A * b^2) := by
    rwa [Ring.Escape.exitStarts_iff, sub_zero]
  obtain ⟨j, hj⟩ := cover_index zero_lt_one hA hn hlen hi
  apply h j x y q
  · have hj' : |(y : ℝ) - (↑(j.val * n : ℤ) : ℝ)| ≤ (n : ℝ) := by
      rw [abs_le]
      exact_mod_cast (show -(n : ℤ) ≤ y - j.val * n ∧ y - j.val * n ≤ n from hj)
    exact hj'.trans (by simpa only [n, one_mul] using hu)
  · rwa [read_field hω]

end ScaleShortfall

end TetrominoDeposition.Cell
