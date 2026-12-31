/-
Le Chen. Translate the one-panel minimum to every deterministic panel of a prescribed
test. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PanelCompare
public import TetrominoDeposition.Shells.Selected.PanelMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Diameter (Data Region)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (D : Data Ω) {P : Measure Ω'} {X : ℝ → Ω' → ℝ}

private lemma panel_indep {n : ℕ} {r : ℝ} (hr : 0 < r) (a : ℝ)
    {L : Fin n → AxisZ → ℝ} (hm : ∀ i, Measurable (L i))
    (hl : ∀ i, (Region.mk (a+i.val*r) (a+i.val*r+r) univ).Local (L i)) :
    iIndepFun L D.μ := by
  let R (i : Fin n) := Region.mk (a+i.val*r) (a+i.val*r+r) univ
  have hle (i j : Fin n) (h : i < j) : (R i).hi ≤ (R j).lo := by
    dsimp only [R]
    rw [add_assoc,← add_one_mul,← Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hr.le)
  refine D.clocks.separate _ R (fun _ => lt_add_of_pos_right _ hr) ?_ L hm hl
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hle i j h)
  · exact Or.inr (Or.inl (hle j i h))

lemma panel_supply (hl : Loss P X D.law D.read D.S D.v) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ r : ℝ in atTop,
      ∀ a : ℝ, 0 ≤ a → ∀ n : ℕ, ∀ b : Fin n → ℤ, ∃ L : Fin n → AxisZ → ℝ,
        (∀ᵐ ω ∂D.law, ∀ i, LeastCost (panelPaths a r (d*D.W r) b i (D.read ω))
          D.v ↑(L i (D.read ω))) ∧
        D.μ.real {Y | ∑ i, L i Y ≤ c*n*D.B r} ≤ Real.exp (-c*n) := by
  obtain ⟨k,_,d,rate,hk,_,hd,hrate,hh⟩ := hl
  have hp : 0 < 1+rate := by positivity
  refine ⟨k/(1+rate),d/2,div_pos hk hp,half_pos hd,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with r h hr
  intro a ha n b
  have hB : 0 < D.B r := D.physical.pos r hr
  have hw : 0 < D.W r := pow_pos hB 2
  have hj (i : Fin n) : Short (siteWindow (b i) (d/2*D.W r)) (d*D.W r) := by
    rw [show d*D.W r = 2*(d/2*D.W r) by ring]
    exact panel_short _ (by positivity)
  choose L hu using fun i : Fin n => h.2 (a+i.val*r) (by positivity) _ (hj i)
  have hm i := (hu i).1
  have hi := panel_indep D hr a hm (fun i => (hu i).2.1)
  exact ⟨L,ae_all_iff.mpr (fun i => (hu i).2.2.1),
    panel_moment hB hrate (mul_div_cancel₀ _ hp.ne') hm hi (fun i => (hu i).2.2.2)⟩

end TetrominoDeposition.Shells.Selected
