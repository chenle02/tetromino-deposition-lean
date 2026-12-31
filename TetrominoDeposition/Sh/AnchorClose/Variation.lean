/- Le Chen. V.3. A bin jump costs at most one more than the scaled displacement. Book,
Chapters 16 and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Cuts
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

def Control (X : AxisZ) (a t v R W B L : ℝ) (m : ℕ) : Prop :=
  ∀ p, panel a (m*t) X p → p.start ∈ siteWindow 0 R →
    variation m (twinBins a t W p)/4 - L*m ≤ Refill.cost v p/B

lemma Control.bound {K L t v a B R W : ℝ} {m : ℕ} {X : AxisZ} {p : History}
    (h : Control X a t v R W B L m) (hB : 0 < B)
    (hp : panel a (m*t) X p) (hs : p.start ∈ siteWindow 0 R) (hu : Refill.cost v p ≤ K*m*B) :
    variation m (twinBins a t W p) ≤ 4*(K+L)*m := by
  linarith only [h p hp hs,(div_le_iff₀ hB).mpr hu]

open Diameter (splicePanel bin_change)

lemma variation_cost {a t v W B L : ℝ} {X : AxisZ} {p : History} {m : ℕ}
    (hw : 0 < W) (ht : 0 < t) (hc : Cutting X) (hp : panel a (m*t) X p)
    (hu : (∑ j ∈ Finset.range m, |((splicePanel p a t j).displacement:ℝ)|/(4*W)) - L*m ≤
      ∑ j ∈ Finset.range m, Refill.cost v (splicePanel p a t j)/B) :
    variation m (twinBins a t W p)/4 - (L+1)*m ≤ Refill.cost v p/B := by
  obtain ⟨_,hj,hs⟩ := panel_total hc ht hp v
  conv_rhs at hu => rw [← Finset.sum_div,hs]
  have h (j : ℕ) (h : j < m) :
      jumpSize (twinBins a t W p) j / 4 ≤
        |((splicePanel p a t j).displacement:ℝ)|/(4*W) + 1/4 := by
    have h' : jumpSize (twinBins a t W p) j ≤
        |((splicePanel p a t j).displacement:ℝ)|/W + 1 := bin_change hj hw h
    rw [mul_comm (4:ℝ) W,div_mul_eq_div_div]
    linarith only [h']
  have hh := Finset.sum_le_sum (s := Finset.range m) fun j hj => h j (Finset.mem_range.mp hj)
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  unfold variation
  linarith only [hh,hu,Nat.cast_nonneg (α := ℝ) m]

end TetrominoDeposition.Sh.SquareClose
