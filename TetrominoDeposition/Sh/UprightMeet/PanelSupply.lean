/-
Le Chen. T:sh-order, I10i V.2. Independent minima on fresh panels. Book, Chapter 20.
Adapts Shells.Selected.PanelSupply.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.PanelAxis
public import TetrominoDeposition.Sh.UprightMeet.PanelCompare
public import TetrominoDeposition.Shells.Selected.PanelMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical (Counts Clocks)
open Cell (AxisZ)
open Shells
open Shells.Diameter (Region)
open Shells.Selected (Short panel_short panel_moment)
open Shells.Variables (Scales)

universe u

private lemma panel_indep {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N)
    {n : ℕ} {r : ℝ} (hr : 0 < r) (a : ℝ)
    {L : Fin n → AxisZ → ℝ} (hm : ∀ i, Measurable (L i))
    (hl : ∀ i, (Region.mk (a+i.val*r) (a+i.val*r+r) univ).Local (L i)) :
    let Q := P.map (Cell.stored N (fun _ => full))
    iIndepFun L (Q.prod Q) := by
  let R (i : Fin n) := Region.mk (a+i.val*r) (a+i.val*r+r) univ
  have hle (i j : Fin n) (h : i < j) : (R i).hi ≤ (R j).lo := by
    dsimp only [R]
    rw [add_assoc,← add_one_mul,← Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hr.le)
  dsimp only
  rw [axis_law hN]
  refine Fresh.separate (edge_clocks hN) _ R (fun _ => lt_add_of_pos_right _ hr) ?_ L hm hl
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hle i j h)
  · exact Or.inr (Or.inl (hle j i h))

lemma panel_supply {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g) (hl : Loss.{u} S (g 0)) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ r : ℝ in atTop,
    ∀ a : ℝ, 0 ≤ a → ∀ n : ℕ, ∀ b : Fin n → ℤ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let f := Cell.stored N (fun _ => full)
      let Q := P.map f
      ∃ L : Fin n → AxisZ → ℝ,
        (∀ᵐ ω ∂P.prod P, ∀ i, IsLeast
          (panelCosts (g 0) a r (d*S.W r) b i (Prod.map f f ω)) (L i (Prod.map f f ω))) ∧
        (Q.prod Q).real {Y | ∑ i, L i Y ≤ c*n*S.B r} ≤ Real.exp (-c*n) := by
  obtain ⟨k,_,d,rate,t₁,hk,_,hd,hrate,_,hh⟩ := hl
  have hp : 0 < 1+rate := by positivity
  refine ⟨k/(1+rate),d/2,div_pos hk hp,half_pos hd,?_⟩
  filter_upwards [eventually_ge_atTop t₁,eventually_gt_atTop 0] with r ht hr
  intro a ha n b Ω _ P _ N hN f Q
  let _ : IsProbabilityMeasure Q := axis_prob hN
  have hB : 0 < S.B r := hs.pos r hr
  have hw : 0 < S.W r := pow_pos hB 2
  have hj (i : Fin n) : Short (siteWindow (b i) (d/2*S.W r)) (d*S.W r) := by
    rw [show d*S.W r = 2*(d/2*S.W r) by ring]
    exact panel_short _ (by positivity)
  have hc := Real.coe_toNNReal r hr.le
  have h := (hh Ω P N hN r.toNNReal (ht.trans_eq hc.symm)).2.2.2
  rw [hc] at h
  choose L hu using fun i : Fin n => h (a+i.val*r) (by positivity) _ (hj i)
  have hm i := (hu i).1
  have hi := panel_indep hN hr a hm (fun i => (hu i).2.1)
  exact ⟨L,ae_all_iff.mpr (fun i => (hu i).2.2.1),
    panel_moment (P := Q.prod Q) hB hrate (mul_div_cancel₀ _ hp.ne') hm hi (fun i => (hu i).2.2.2)⟩

end TetrominoDeposition.Sh.Upright.Trace.Meet
