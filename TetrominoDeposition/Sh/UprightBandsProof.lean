/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. A single band
reader works for every clock model and error tolerance.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofCheap
public import TetrominoDeposition.Sh.UprightBandsProofSelect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh

open Cell (AxisZ)

open Shells Shells.Variables
open Shells.Interior.BarBand
open Upright (SupportBounds SlabCosts ForceBounds)
open Upright.Bands (Estimate mass)

universe u

/-- The simultaneous bound of III.3 and the lower half of IV.1 suffice.
No restriction is placed on the weight list outside the regular records. -/
theorem Upright.Bands.of_slab (paths : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ}
    (hS : S.Physical g) (hs : SupportBounds S g) (hc : SlabCosts.{u} S g)
    (hf : ForceBounds.{u} S (g 0)) : Estimate.{u} S (g 0) := by
  intro D hD
  let F (t a : ℝ) (y : ℤ) :=
    select a (a+t/8) (g 0) (D*S.B t) (siteWindow y (D*S.W t))
  refine ⟨F,?_,?_⟩
  · intro t _ a y
    exact ⟨select_meas _ _ _ _ _,select_local _ _ _ _ _,
      fun _ hx => (select_spec hx (Diameter.site_finite _ _)).1⟩
  intro ρ hρ
  obtain ⟨k,hk,h⟩ := cheap paths hS hs hc hf hD hρ
  refine ⟨k,by exact_mod_cast hk,?_⟩
  filter_upwards [h] with t ht a y Ω _ P _ N hn
  have hm : Measurable (fun X => mass (F t a y X)) :=
    mass_meas.comp (select_meas _ _ _ _ _)
  have he := measurableSet_lt (measurable_const (a := (k:ℝ))) hm
  change (law P N).real {X | (k:ℝ) < mass (F t a y X)} ≤ ρ
  rw [transport hn he]
  refine le_trans ?_ (ht a y hn)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(Upright.Slab.model hn).regular] with ω hw hmass hl
  exact (not_lt_of_ge ((select_spec hw (Diameter.site_finite _ _)).2 k hl).le) hmass

/-- P:sh-bar-count V.3, the band alternative and the uniform mass bound. -/
theorem uprightBands : UprightBands.{u} :=
  ⟨flow,fun paths _ _ hS _ _ hs hc hf => Upright.Bands.of_slab paths hS hs hc hf⟩

end TetrominoDeposition.Sh
