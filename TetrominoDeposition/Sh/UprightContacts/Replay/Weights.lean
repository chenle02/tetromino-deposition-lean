/-
Le Chen. I5. Monotonicity and the split by largest failed level. Book, Chapter 20.
Adapted from Q7.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Cumulative
public import TetrominoDeposition.Sh.UprightContacts.Core.Redraw
public import TetrominoDeposition.Cell.SiteRedrawClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Replay

open Graphical IntegerContacts

lemma weight_mono (n : Counts) (t s : Time) (A B : Sources) (a : ℤ) (k : ℕ) {h H : ℝ}
    (hH : h ≤ H) : IntegerContacts.weight n t A B a h k s ≤ IntegerContacts.weight n t A B a H k s := by
  unfold IntegerContacts.weight
  by_cases hc : Contact n t s A B a h
  · rw [indicator_of_mem (show s ∈ {v | Contact n t v A B a h} from hc),
      indicator_of_mem (show s ∈ {v | Contact n t v A B a H} from hc.mono hH)]
    exact pow_le_pow_left₀ bot_le (earlier_mono n t s A B hH) k
  · rw [indicator_of_notMem (show s ∉ {v | Contact n t v A B a h} from hc)]
    exact bot_le

/-- A summable list of failures has a largest failed level almost surely. The
integral over the failure at level zero is at most the sum over that level. -/
lemma largest_integral {β : Type*} [MeasurableSpace β] (ν : Measure β) (Φ : ℕ → Set β) (E : Set β)
    (f : β → ℝ≥0∞) (hs : ∑' J, ν (Φ J) ≠ ∞) :
    (∫⁻ w in E ∩ Φ 0, f w ∂ν) ≤
      ∑' J, ∫⁻ w in {w | w ∈ Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'} ∧ w ∈ E}, f w ∂ν := by
  have sub : E ∩ Φ 0 ≤ᵐ[ν]
      ⋃ J, {w | w ∈ Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'} ∧ w ∈ E} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_limsup_atTop_eq_zero hs)] with w hw g
    rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at hw
    obtain ⟨J₀,hJ₀⟩ := hw
    obtain ⟨J,h1,h2⟩ := Cell.Competition.largest_level g.2 hJ₀
    exact mem_iUnion.2 ⟨J,⟨h1,h2⟩,g.1⟩
  exact (lintegral_mono_set' sub).trans (lintegral_iUnion_le _ _)

end TetrominoDeposition.Sh.Upright.Replay
