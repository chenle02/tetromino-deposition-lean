/- Le Chen. V.3. One coarse subdivision bounds the full cost from below. Book, Chapters 16
and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Join
public import TetrominoDeposition.Sh.AnchorClose.Supply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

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
universe u
variable {g : ℝ → ℝ} {S : Scales}

lemma floor_bound (hv : AnchorInverseScale.{u}) (hg : Cuts.Speed.{u} g) (phys : S.Physical g)
    {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ T : ℝ in atTop, ∀ a,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} (hN : Clocks P N),
        let D := world hN phys
        D.law.real {ω | ¬ CostFloor (D.read ω) a T D.v (K*D.W T) (H*D.B T)} ≤ δ := by
  obtain ⟨L,r,hL,hr,hs⟩ := supply hv hg phys hK
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((twin_rate_small K).eventually (gt_mem_nhds hδ))).exists
  refine ⟨L*m,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((m:ℝ)*r)] with T hT
  intro a Ω _ P _ N hN D
  have hm₀ : (0:ℝ) < m := by positivity
  let t := T/m
  have heq : (m:ℝ)*t = T := mul_div_cancel₀ T hm₀.ne'
  have hr' : r ≤ t := (le_div_iff₀ hm₀).mpr ((mul_comm r (m:ℝ)).trans_le hT)
  have ht := zero_lt_one.trans_le (D.physical.t₀_ge.trans (hr.trans hr'))
  have htT : t ≤ T := (le_mul_of_one_le_left ht.le (Nat.one_le_cast.mpr hm)).trans_eq heq
  refine (measureReal_mono ?_).trans ((hs m hm t hr' a hN).trans he.le)
  intro ω hbad h
  change Control _ _ _ _ _ _ _ _ _ at h
  rw [Control,heq] at h
  apply hbad
  intro p hp hw
  have hu := h p hp hw
  have hn : 0 ≤ variation m (twinBins a t (D.W t) p) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlow : -(L*m) ≤ Refill.cost D.v p / D.B t := by linarith only [hu,hn]
  rw [← neg_mul]
  exact (mul_le_mul_of_nonpos_left (D.physical.mono ht (ht.trans_le htT) htT)
    (neg_nonpos.mpr (by positivity : 0 ≤ L*(m:ℝ)))).trans
    ((le_div_iff₀ (D.physical.pos _ ht)).mp hlow)

end TetrominoDeposition.Sh.SquareClose
