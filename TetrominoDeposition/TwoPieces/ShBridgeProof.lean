/-
Le Chen. T:sh-order. The bridge from the flat columns to `VarianceOrder`. Every flat
solution of the written rule equals `flow raise` almost surely (U1), so the variance bounds at
real t are those of the column at `t.toNNReal`.
-/
module

public import TetrominoDeposition.TwoPieces.ShBridgeTarget
public import TetrominoDeposition.TwoPieces.ShJarProofFlow
public import TetrominoDeposition.Graphical.Construction

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.TwoPieces

open Graphical

universe u

/-- The bridge for a written rule that agrees with `raise` on the footprint of its piece. -/
theorem variance_of_flow {rule : Rule ℕ} {g : Mark}
    (hr : ∀ j ∈ footprint g, ∀ v, rule g j v = raise g j v) (h : FlowOrder.{u} g) :
    VarianceOrder.{u} rule g := by
  obtain ⟨c, C, t₀, h1, h2, h3, h⟩ := h
  refine ⟨c, C, t₀, h1, h2, h3, ?_, ?_⟩
  · obtain ⟨S, m, P, hP, N, _, hN⟩ :=
      graphicalConstruction.{u}.2.1 (Measure.dirac barMark) inferInstance
    exact ⟨S, m, P, hP, N, hN.1⟩
  · intro S _ P _ N hN
    refine ⟨⟨_, ShJar.flat_solution hr hN⟩, ?_⟩
    intro H hH t ht
    have e : ((t.toNNReal : Time) : ℝ) = t :=
      Real.coe_toNNReal t (zero_le_one.trans (h3.trans ht))
    have eq : (fun ω => (H ω t.toNNReal 0 : ℝ)) =ᵐ[P]
        fun ω => ((flow raise (N ω) (fun _ => g) 0 0 t.toNNReal 0 : ℕ) : ℝ) := by
      filter_upwards [ShJar.flat_unique hr hN hH] with ω hω
      rw [hω]
    have o := h S P N hN t.toNNReal (ht.trans_eq e.symm)
    unfold Sh.OrderAt at o
    rw [e] at o
    dsimp only
    rw [variance_congr eq]
    exact ⟨(memLp_congr_ae eq).mpr o.1, o.2⟩

/-- **The bridge of U9.** -/
theorem shBridge : ShBridge.{u} := by
  constructor
  · rintro ⟨c, C, t₀, h1, h2, h3, h⟩
    exact variance_of_flow ShJar.square_raise
      ⟨c, C, t₀, h1, h2, h3, fun Ω _ P _ N hN t ht => (h Ω P N hN t ht).2⟩
  · exact variance_of_flow ShJar.bar_raise

end TetrominoDeposition.TwoPieces
