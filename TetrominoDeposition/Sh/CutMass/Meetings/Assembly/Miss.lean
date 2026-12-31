/- Le Chen. V.2. A uniform fresh bound before exposing either extreme.
Use Shells.Selected.panel_moment for the measurable minima. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Assembly.Panels
public import TetrominoDeposition.Sh.CutMass.Meetings.Assembly.Sum
public import TetrominoDeposition.Shells.Selected.PanelMoment
public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

open ProbabilityTheory

universe u

/-- An estimate for the whole piece, without conditioning on diameter or on cost. -/
def MissBound (S : Scales) (v c d r₀ : ℝ) : Prop :=
  ∀ r : ℝ, r₀ ≤ r → ∀ (T : Time), 0 < T → ∀ (A : Sources) (right : Bool) (m : ℕ), 0 < m →
    ∀ a : ℝ, -(T:ℝ) ≤ a → a+m*r ≤ 0 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        P.real {ω | Avoid v a r (d*S.W r) (c*m*S.B r) m T A right (N ω)} ≤ Real.exp (-c*m)

lemma miss (loss : BinLoss.{u}) (exposure : PanelExposure.{u})
    {g : ℝ → ℝ} {S : Scales} (hg : Speed.{u} g) (hs : S.Physical g) :
    ∃ c d r₀ : ℝ, 0 < c ∧ 0 < d ∧ MissBound.{u} S (g 0) c d r₀ := by
  obtain ⟨k,d,rate,r₀,hk,hd,ht,h₀,hbin⟩ := loss g S hg hs
  let c := k/(1+rate)
  have hrate : 0 < 1+rate := by positivity
  have hc : (1+rate)*c = k := mul_div_cancel₀ _ hrate.ne'
  refine ⟨c,d,r₀,div_pos hk hrate,hd,?_⟩
  intro r hr T hT A right m hm a ha hb Ω _ P _ N hn
  have hr' := zero_lt_one.trans_le (h₀.trans hr)
  have hw := mul_pos hd (Diameter.power_width_pos hs hr')
  refine exposure T hT A right m hm a r (g 0) _ _ hr' ha hb hw.le Ω P N hn _
    (Real.exp_pos _).le ?_
  intro centres
  have hi (i : Fin m) : a+i.val*r+r ≤ 0 := by
    have he : (i.val:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    linarith only [hb,mul_le_mul_of_nonneg_right he hr'.le]
  choose L hL hmin hexp using
    fun i => hbin r hr (a+i.val*r) (hi i) (centres i) Ω P N hn
  let Z (i : Fin m) (ω : Ω) := L i (panel (a+i.val*r) r (N ω))
  have hz : iIndepFun Z P := (panels (m := m) hn a hr').comp L hL
  have hz' (i : Fin m) : Measurable (Z i) := (hL i).comp ((panel_meas _ _).comp hn.1)
  refine le_trans ?_ (Selected.panel_moment (hs.pos r hr') ht hc hz' hz hexp)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr hmin] with ω hω
  rintro ⟨p,hp,hcost,hsites⟩
  exact (panel_sum hr' hp hsites (L := fun i => Z i ω) (v := g 0)
    (fun i q hq hs' => (hω i).2 ⟨q,hq,hs',rfl⟩)).trans hcost

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly
