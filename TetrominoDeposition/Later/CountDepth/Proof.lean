/-
Le Chen. L:count-depth, Book, Chapter 6. Pass the existing incoming-search bounds to a finite
sample and reduce the step displacement to a shortest representative on the ring.
-/
module

public import TetrominoDeposition.Later.CountDepth.Target
import TetrominoDeposition.Ring.Blocks
import TetrominoDeposition.Ring.SearchDepth
import TetrominoDeposition.Ring.Influence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.IdentDistrib

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Later

/-- Dependence on earlier columns, for exactly m independent uniform anchors. -/
theorem countDependence.{u} : CountDependence.{u} := by
  intro L _ _
  obtain ⟨offset, lengths, paths⟩ := Ring.search_bounds L
  refine ⟨?_, fun A z => lengths A .output z, fun w hw => (paths w).2 hw, ?_⟩
  · intro m Ω _ P _ A hA z
    -- Compare with a separate stream. Only its first m coordinates are observed.
    let ν := uniformOn (univ : Set (ZMod L))
    let Q := Measure.infinitePi fun _ : ℕ => ν
    have h : Ring.IID Q ν id :=
      ⟨measurable_id, iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
        fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).hasLaw⟩
    let depth := fun a : Fin m → ZMod L => Ring.depth .output (List.ofFn a) z
    have same : IdentDistrib (fun ω => depth (A ω))
        (fun w => Ring.depth .output (Ring.slice w 0 m) z) P Q := by
      simpa only [Function.comp_def, id_eq, Ring.slice, zero_add, Ring.prefix_list, depth] using
        (hA.identDistrib (h.prefix_law m)).comp (measurable_of_countable depth)
    obtain ⟨_, tail, integrable, bound⟩ := Ring.count_depth h .output 0 m z
    have expLaw := same.comp (measurable_of_countable (fun k : ℕ => Real.exp k))
    refine ⟨?_, expLaw.integrable_iff.mpr integrable, expLaw.integral_eq.trans_le bound⟩
    intro k _
    have eq := same.measure_mem_eq (Set.to_countable (Ici k)).measurableSet
    exact (congrArg ENNReal.toReal eq).trans_le (tail k)
  · intro a b hb c hc
    -- c-b is a lift even when distinct offsets coincide modulo L.
    let d := (a + (c : ZMod L)) - (a + (b : ZMod L))
    have lift : (d.valMinAbs : ZMod L) = ((c - b : ℤ) : ZMod L) := by
      rw [ZMod.coe_valMinAbs, Int.cast_sub]
      exact add_sub_add_left_eq_sub _ _ _
    refine (ZMod.natAbs_min_of_le_div_two L _ _ lift d.natAbs_valMinAbs_le).trans ?_
    have hbnd := abs_le.mp (offset b hb c hc)
    omega

end TetrominoDeposition.Later
