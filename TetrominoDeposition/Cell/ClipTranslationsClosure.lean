/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ShiftBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem clipTranslations : ClipTranslations.{v} := by
  intro D₀ hD
  refine ⟨8*D₀,by linarith,?_⟩
  intro α Ω _ P _ N M hc T s l j n _hT hj hn _ht hl b w m z q A R π S B H W L
    _hz _hq hA hR hπ _hS hB hB' hB'' hH D F G X Q t h Y hx hm hg he hy U Z V I
  have hd : 0 < D₀ := by linarith
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨ρ,hρ,hc',J,hj',he'⟩ := build_model hc
  have hu := ((equal_projection hc' hj' he' T w).comp (ramp_meas b m z q)).memLp_snd hx.1
  have hp : RecordModel P ρ J D G (hu.toLp _) := ⟨hj',he',hu.coeFn_toLp⟩
  have hs : ∀ a ∈ shifts L, across j n (fun i k =>
      |pairing P (X-Y i a) (Z i k ∘ D)|) ≤ 8*D₀*A^(-(290:ℝ))*S^2*π :=
    fun a ha => hp.shift_bound hc' hl hB.le hA hd hπ hB'' (a*(W:ℤ))
      (fun i hi k hk => (he i hi k hk).2) (hy a ha)
  refine ⟨fun i hi k hk => hp.slot_bounds hc' hl hk W L hB.le hd hr hπ (he i hi k hk),
    hp.clip_budget hc' hl hB.le hd hr hπ hR hx.2.2.2 he,?_,
    hp.shift_mean_budget hc' hl B W L hs,?_,
    hp.parent_budget hc' hl hH hB hB' hD hr hπ hR hx hg W L⟩
  · exact fun a ha => ⟨hs a ha,fun i _ k hk => hp.inverse_pair hc'
      ((sub_times hk l).trans hl) (t i) B (a*(W:ℤ))⟩
  intro i hi
  exact flag_cost (changed_law hc' hj' he' T (t i) s w) hH hD hr hπ hm (hg i hi)

end TetrominoDeposition.Cell
