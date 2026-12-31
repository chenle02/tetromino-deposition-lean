/-
Le Chen. Ordinary connections on all subintervals, from L:power-segment. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest

universe u

open PowerConnection

/-- L:power-connection, conditional only on L:power-segment. No choice
of clock space or realization enters the test on fields. -/
theorem connectionFromSegment : ConnectionFromSegment.{u} := by
  intro α ha hs
  obtain ⟨D, hd, ⟨K, k, hK, hk, plain⟩, _⟩ := hs
  let H : Decay := ⟨D, K, k, hd, hK, hk⟩
  obtain ⟨Ω₀, _, P₀, _, N₀, M₀, hc₀⟩ := bits_exist.{u} α
  let v := velocity P₀ N₀ (marks ∘ M₀) 0
  have hv : 0 ≤ v := by
    have h := (cellReach.2 α ha Ω₀ P₀ N₀ M₀ hc₀).2.2 0
    simp only [abs_zero, mul_zero, add_zero] at h
    exact (sub_nonneg.mpr α.2.2).trans h
  refine ⟨H.finalPower, H.upper α v, H.lower α v,
    H.final_pos, H.upper_one, H.lower_pos ha hv, ?_⟩
  intro ε he he1 L hL W hw hm s₀ i
  let S : Scale α := ⟨v, ε, W, L, ha, hv, he, he1, H.scale_size he he1 hL,
    hw, H.scale_width hm⟩
  refine ⟨badSlab S s₀ i (H.upper α v), slab_local, ?_⟩
  intro Ω _ P _ N M hc
  have e : velocity P N (marks ∘ M) 0 = S.v := congrFun (velocity_same hc hc₀) 0
  dsimp only
  rw [e]
  have motion : Motion H S P N M := by
    intro t ht y
    have f := plain t t ht le_rfl y S.τ S.τ_pos S.τ_one Ω P N M hc
    dsimp only at f
    rw [e] at f
    exact f
  refine ⟨(sum_cost hc motion H.upper_ge s₀ i).trans (H.pay S hL), ?_⟩
  filter_upwards [(depth_and_good hc.1).2] with ω hn
  exact connected (S := S) (M := M ω) hn H.upper_ge

end TetrominoDeposition.Cell
