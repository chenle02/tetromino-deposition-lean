/-
Le Chen. The line box estimate from the first ratios and the whole-duration penalty. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Application
public import TetrominoDeposition.Ring.ConditionalBox.Allowance
public import TetrominoDeposition.Ring.ConditionalBox.Reader
public import TetrominoDeposition.Cell.IntegerSpeed
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Box

/-- Choose the exponential test factor and both final constants before
the realization of the clocks. The dyadic tests charge at the common
rate 1/(2 B), including through either layer of a launch. -/
theorem conditionalBox.{u} : ConditionalBox.{u} := by
  refine ⟨box_reader,?_⟩
  intro α _
  refine ⟨Cell.bits_exist α,?_⟩
  intro B t₀ a R A c hr hA hc
  let H := max 1 (8/c)
  have hH : 1 ≤ H := le_max_left _ _
  have hcH : 8 ≤ c * H := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (le_max_right _ _)
  obtain ⟨K,hK,charge⟩ := allowance_exists hr (zero_lt_one.trans_le hH)
  refine ⟨max K (4*A),hK.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hm v hp s t hst ht z D u hd hu b J ok F
  have hs := Cell.speed_bounds (Cell.cell_inputs hm) .output 0
  have hv : 0 ≤ v := zero_le_one.trans hs.1
  have hv' : v ≤ 96 * Real.exp 1 := by
    exact hs.2.trans_eq (by rw [abs_zero, add_zero, mul_one])
  let U := u + Real.log (2+D)
  have hU := log_parameter hu hd
  refine ⟨box_null hm J s t hst v (1/(2*b)) (max K (4*A)*b*U) hv,?_⟩
  obtain ⟨k,hk,hl⟩ := last_level (zero_lt_one.trans_le hr.1) ht
  have hcost := charge _ U k ht hU hk hl v hv hv'
  have hb := hr.2.2.2.1 _ ht
  have hallow := hcost.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left K (4*A)) hb.le) (zero_le_one.trans hU))
  exact (box_failure hm hp hr hA hH hcH hv hst ht k hk z D u hd hu hallow).trans
    (mul_le_mul_of_nonneg_right (le_max_right K (4*A)) (Real.exp_pos _).le)

end TetrominoDeposition.Ring
