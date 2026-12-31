/-
Le Chen. Integer bins for the clipped sites and their total displacement. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Free (bin)

variable {S : Scales} {s : ℝ} {z i j x y : ℤ}

def idx (S : Scales) (s : ℝ) (z x : ℤ) := (x-z) / ⌈S.W s⌉

lemma idx_mem (hw : 1 ≤ S.W s) (z x : ℤ) : x ∈ bin S s z (idx S s z x) := by
  let w := ⌈S.W s⌉
  have hw' : 0 < w := Int.ceil_pos.mpr (zero_lt_one.trans_le hw)
  have hi : (x-z)/w * w ≤ x-z := Int.ediv_mul_le _ hw'.ne'
  have hj := Int.lt_ediv_add_one_mul_self (x-z) hw'
  change z + (x-z)/w * w ≤ x ∧ x < z + ((x-z)/w + 1)*w
  omega

lemma site_bounds (hx : x ∈ bin S s z i) :
    (z:ℝ) + i * (⌈S.W s⌉:ℝ) ≤ x ∧
    (x:ℝ) < z + ((i:ℝ) + 1) * (⌈S.W s⌉:ℝ) := by
  exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩

lemma bin_span (hw : 1 ≤ S.W s) (hx : x ∈ bin S s z i) (hy : y ∈ bin S s z j) :
    |(y:ℝ)-x| ≤ 2*S.W s * (stepSize i j + 1) := by
  let w : ℝ := ⌈S.W s⌉
  have hw' : 0 ≤ w := zero_le_one.trans (hw.trans (Int.le_ceil _))
  have hu : w ≤ 2*S.W s := by
    unfold w
    linarith only [Int.ceil_lt_add_one (S.W s),hw]
  obtain ⟨hi,hi'⟩ := site_bounds hx
  obtain ⟨hj,hj'⟩ := site_bounds hy
  unfold stepSize
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ |(j:ℝ)-i| + 1))
  rw [abs_le]
  unfold w
  constructor
  · linarith only [hi',hj,mul_le_mul_of_nonneg_left (neg_le_abs ((j:ℝ)-i)) hw']
  · linarith only [hj',hi,mul_le_mul_of_nonneg_left (le_abs_self ((j:ℝ)-i)) hw']

def distance (k : ℕ) (b : ℕ → ℤ) :=
  ∑ j ∈ Finset.range k, stepSize (b j) (b (j+1))

lemma total_distance (hw : 1 ≤ S.W s) (z : ℤ) (k : ℕ) (x : ℕ → ℤ) :
    |(x k:ℝ)-x 0| ≤ 2*S.W s*(distance k (idx S s z ∘ x)+k) := by
  have hn := Finset.abs_sum_le_sum_abs
    (fun j => (x (j+1):ℝ)-x j) (Finset.range k)
  rw [Finset.sum_range_sub (fun j => (x j:ℝ))] at hn
  refine hn.trans ((Finset.sum_le_sum (fun j _ =>
    bin_span hw (idx_mem hw z (x j)) (idx_mem hw z (x (j+1))))).trans_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rfl

end TetrominoDeposition.Shells.Common
