/-
Le Chen. Exchange at two outputs and the tilted score forced by an excess route. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Base
public import TetrominoDeposition.Cell.CompareFlow
public import TetrominoDeposition.Cell.FixedTailsTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical

lemma grid_exchange {n : Counts} (hn : good n) (m : Marks) (t : Time)
    {h : ℝ} (hh : 0 < h) {i j : ℤ} (hij : i ≤ j) :
    lineScore n m i (initialWindow t) .output h ≤
      lineScore n m j (initialWindow t) .output h + h * ((j : ℝ) - i) +
      (lineScore n m i (initialWindow t) .output 0 -
        lineScore n m j (initialWindow t) .output 0) := by
  have hm : Monotone ((fun x : ℤ => h * (x : ℝ)) - (fun x : ℤ => 0 * (x : ℝ))) := by
    intro x y hxy
    simp only [Pi.sub_apply,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) hh.le
  have hc := flow_order hn hm m (show (0 : Time) ≤ t from bot_le) hij
  simp only [Pi.sub_apply] at hc
  simp only [← affine_height hn]
  linarith only [hc]

private lemma grid_algebra {h b e L x y j v q A F : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hl : L ≤ e / 4 * (h * b))
    (hq : -L ≤ (q - v) / b) (hx : 1 + e < (x - y) / b ^ 2)
    (hj : j - y ≤ e / 4 * b ^ 2)
    (ha : q + h * (x - y) ≤ A + h * (j - y) + F) :
    e / 2 ≤ max ((A - v) / (h * b ^ 2) - 1) 0 + F / (h * b ^ 2) := by
  apply le_trans _ (add_le_add (le_max_left _ _) le_rfl)
  rw [sub_add_eq_add_sub,le_sub_iff_add_le,← add_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hl' := mul_le_mul_of_nonneg_right hl hb.le
  have hq' := (le_div_iff₀ hb).mp hq
  have hx' := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp hx) hh
  have hj' := mul_le_mul_of_nonneg_left hj hh.le
  linarith only [hl',hq',hx',hj',ha]

variable {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits}

/-- A signed excess gives either a large positive part at the grid point to
the right or a large flat increment. -/
lemma grid_force {v₀ h b e L F : ℝ} {ω : Ω} {t : Time} {x y j q : ℤ}
    (hn : good (N ω)) (hb : 0 < b) (hh : 0 < h) (hl : L ≤ e / 4 * (h * b))
    (hw : q ∈ weightsAt (N ω) (marks (M ω)) 0 t x y)
    (hq : -L ≤ ((q : ℝ) - (t : ℝ) * v₀) / b)
    (hx : 1 + e < ((x : ℝ) - y) / b ^ 2)
    (hyj : y ≤ j) (hj : (j : ℝ) - y ≤ e / 4 * b ^ 2)
    (hf : scoreFromZero N (marks ∘ M) .output 0 y t ω -
      scoreFromZero N (marks ∘ M) .output 0 j t ω ≤ F) :
    e / 2 ≤ max (tilted N M v₀ h b t j ω - 1) 0 + F / (h * b ^ 2) := by
  obtain ⟨cs,hw⟩ := hw
  apply grid_algebra hb hh hl hq hx hj
  exact (FixedTails.route_le (p := (cs,x,q)) hn hw h).trans
    ((grid_exchange hn (marks (M ω)) t hh hyj).trans (add_le_add le_rfl hf))

end TetrominoDeposition.Cell.PhysicalExcess
