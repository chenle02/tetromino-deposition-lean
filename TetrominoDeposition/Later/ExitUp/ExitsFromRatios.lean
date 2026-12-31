/-
Le Chen. T:exit-up. The small band and the larger range for
the lower exit have different quantifiers.
-/
module

public import TetrominoDeposition.Later.ExitUp.Exits.Limit

@[expose] public section
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover.Parts

open Exits

theorem exitsFromRatios : ExitsFromRatios := by
  intro V U hc hu
  obtain ⟨r,hr⟩ := inverse hu hc.1
  refine ⟨⟨r,?_,inverse_error hu hr⟩,?_⟩
  · intro ε he he'
    have root := hr ε he he'
    refine ⟨root.1,root.2.1,root.2.2,?_,hit_limit hc hu he he' root⟩
    filter_upwards [eventual_hit hc hu he he'] with α h
    obtain ⟨t,ht,-,et,eq⟩ := h
    rw [varianceRatio,ite_eq_right ht.ne'] at eq
    exact ⟨t,ht,et,eq⟩
  · intro ε he he'
    obtain ⟨z,hz,eq,unique,barrier⟩ := hc.2.2.2 ε he he'
    refine ⟨z,hz,eq,unique,le_liminf_of_le (by isBoundedDefault) ?_⟩
    filter_upwards [lower_bound hc hu he, self_mem_nhdsWithin] with α h ha
    rw [ENNReal.ofReal_max, ENNReal.ofReal_coe_nnreal]
    exact max_le h (barrier α ha)

end TetrominoDeposition.Later.Crossover.Parts
