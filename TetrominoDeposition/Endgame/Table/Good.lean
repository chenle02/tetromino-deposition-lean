/-
Le Chen. Assembly of the exchange table: every marked clock law has a good clock set, for
every exponent of the horizon.
-/
module

public import TetrominoDeposition.Exchange.PriceSampleDefs
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Exchange

open Graphical Cell

/-- Every marked clock law has a good clock set. -/
theorem good_exists {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Graphical.Counts) (B : Ω → Cell.Bits) (α : unitInterval) (ζ : ℝ)
    (h : MarkedClocks α P N B) : ∃ good : Set Ω, GoodSet P N B ζ good := by
  have hc : Graphical.Clocks P N := h.1
  have hg : ∀ᵐ ω ∂P, Graphical.good (N ω) := (Graphical.depth_and_good hc).2
  have hq : ∀ᵐ ω ∂P, ∀ (a : ℤ) (q : ℚ), ¬ Graphical.ring (N ω) a (Real.toNNReal (q : ℝ)) := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro q
    exact quiet_at h.1 a _
  have h0 : ∀ᵐ ω ∂P, ∀ a : ℤ, ¬ Graphical.ring (N ω) a 0 :=
    ae_all_iff.mpr fun a => quiet_at h.1 a 0
  have hh : ∀ᵐ ω ∂P, ∀ (a : ℤ) (m : ℕ) (q : ℚ),
      ¬ Graphical.ring (N ω) a (Real.toNNReal (((m : ℝ) ^ (1 + ζ)) - (q : ℝ))) := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro m
    apply ae_all_iff.mpr
    intro q
    exact quiet_at h.1 a _
  let S : Set Ω := {ω | Graphical.good (N ω) ∧
    (∀ (a : ℤ) (q : ℚ), ¬ Graphical.ring (N ω) a (Real.toNNReal (q : ℝ))) ∧
    (∀ a : ℤ, ¬ Graphical.ring (N ω) a 0) ∧
    (∀ (a : ℤ) (m : ℕ) (q : ℚ),
      ¬ Graphical.ring (N ω) a (Real.toNNReal (((m : ℝ) ^ (1 + ζ)) - (q : ℝ))))}
  have hS : ∀ᵐ ω ∂P, ω ∈ S := by
    filter_upwards [hg, hq, h0, hh] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨D, hd, hm, hz⟩ := exists_measurable_superset_of_null (μ := P) (ae_iff.mp hS)
  have hae : ∀ᵐ ω ∂P, ω ∈ Dᶜ := by
    rw [ae_iff]
    simpa using hz
  have hS_for : ∀ ω ∈ Dᶜ, ω ∈ S := by
    intro ω hω
    by_contra hmem
    exact hω (hd hmem)
  exact ⟨Dᶜ, hm.compl, hae, fun ω hω => (hS_for ω hω).1, fun ω hω => (hS_for ω hω).2.1,
    fun ω hω => (hS_for ω hω).2.2.1, fun ω hω => (hS_for ω hω).2.2.2⟩

end TetrominoDeposition.Exchange
