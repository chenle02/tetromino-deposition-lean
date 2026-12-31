/- Le Chen. V.3. Q10 supplies a uniform bound over all paths from the initial window. Book,
Chapters 16 and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Variation
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Square
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Test
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.PathSum
public import TetrominoDeposition.Shells.Tilted.UniformBins
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

open Graphical
open Diameter (grid grid_card power_width_pos power_width_linear)
open Crossing.Slab
universe u
variable {g : ℝ → ℝ} {S : Scales}

lemma supply (hv : AnchorInverseScale.{u}) (hg : Cuts.Speed.{u} g) (phys : S.Physical g)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ L r : ℝ, 0 < L ∧ S.t₀ ≤ r ∧ ∀ (m : ℕ), 0 < m → ∀ t, r ≤ t → ∀ a,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} (hN : Clocks P N),
        let D := world hN phys
        D.law.real {ω | ¬ Control (D.read ω) a t D.v (K*D.W (m*t))
          (D.W t) (D.B t) L m} ≤ twinRate K m := by
  obtain ⟨C,c,t₀,hC,hc,_,hb⟩ := III2.fixed_tails hv hg phys
  have hI : III2.Panel.Penalty.{u} (g 0) S.B t₀ C c :=
    fun Ω _ P _ N hN T hT z hz => (hb Ω P N hN T hT z hz).1
  have hr : S.t₀ ≤ max S.t₀ t₀ := le_max_left _ _
  obtain ⟨L,hL,hpath⟩ := III2.Panel.path_sum.{u} (half_pos hc)
    (Tilted.levelBound_pos hC (half_pos hc))
  refine ⟨L+1,_,by positivity,hr,?_⟩
  intro m hm t ht a Ω _ P _ N hN D
  have h₀ := zero_lt_one.trans_le (phys.t₀_ge.trans (hr.trans ht))
  have hW := power_width_pos phys h₀
  have hR : S.W (m*t) ≤ m*S.W t := by
    have ht' := le_mul_of_one_le_left h₀.le (Nat.one_le_cast.mpr hm)
    have hu := power_width_linear phys (hr.trans ht) ht'
    rwa [mul_div_cancel_right₀ _ h₀.ne'] at hu
  have bins := III2.Panel.uniform_bins III2.facts phys hC hc (Anchor.full_marked hN) hI
  have hu := hpath D.meas D.clocks phys hr bins t ht a m (grid (K*m+1)) 0
  simp only [zero_div,add_zero] at hu
  refine le_trans ?_ (hu.trans (mul_le_mul_of_nonneg_right (grid_card
    (le_add_of_nonneg_left (mul_nonneg hK (Nat.cast_nonneg m)))) (Real.exp_pos _).le))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hbad hgood
  apply hbad
  intro p hp hs
  have hc := D.cut _ hω.1
  obtain ⟨hj,hf,_⟩ := panel_total hc h₀ hp D.v
  exact variation_cost hW h₀ hc hp (hgood _ hj hf (twin_initial hK hW hR hc hp hs))

end TetrominoDeposition.Sh.SquareClose
