/-
Le Chen. Mean loss at each deterministic centre and slab. Book, Chapter 16 (E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.DriftComparison
public import TetrominoDeposition.Cell.PhysicalConfinement.DriftGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

open Gaussian Endgame

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {w t : Time} {v₀ z b ζ K c L C : ℝ} {Y Y' : Ω → ℝ}

lemma strip_mean_bound (hm : MarkedClocks α P N M)
    (hb : 0 < b) (hK : 0 < K) (hw : 1 < ζ*b^2) (hc : 0 < c) (hC : 0 < C)
    (hsmall : C * Real.sqrt (16*ζ) + L/K ≤ c/4)
    (hstat : FlatStats P (flatOrigin N M t v₀ b) c L)
    (ho : ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
      Moment P (fun ω => oscillation n j (PhysicalExcess.gridFlat N M t ω))
        1 C (Real.sqrt n))
    (hmeas : Measurable Y)
    (hy : ∀ᵐ ω ∂P, IsGreatest
      (physicalStripValues (N ω) (marks (M ω)) w t z v₀ b ζ K) (Y ω))
    (hy' : ∀ᵐ ω ∂P, IsGreatest
      (physicalStripValues (N ω) (marks (M ω)) w t (z+(⌈9*ζ*b^2⌉:ℤ)) v₀ b ζ K) (Y' ω))
    (hi : IndepFun Y Y' P) (he : IdentDistrib Y Y' P P) :
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ -(c/4) := by
  let Z := slabZ N M w t v₀ b ⌊z⌋
  let D := spread N M w t z b ζ
  have hs : FlatStats P Z c L := slab_stats hm hstat
  have h2 := hs.2.2.2.1
  have hm2 := hs.2.2.2.2
  obtain ⟨hd,hd'⟩ := spread_bound (w := w) (z := z) hm hb hC hw ho
  refine copy_gain hc hK.le hmeas hi he hs (hd.add (h2.div_const K)) ?_ ?_
  · rw [integral_add' hd (h2.div_const K),integral_div]
    exact (add_le_add hd' (div_le_div_of_nonneg_right hm2 hK.le)).trans hsmall
  · filter_upwards [hy,hy',search_event hm.1] with ω h₁ h₂ hg
    have hD : 0 ≤ D ω := by unfold D spread; positivity
    have h := strip_comparison hg.1 hb hK hw (Or.inl rfl) h₁
    have h' := strip_comparison hg.1 hb hK hw (Or.inr rfl) h₂
    exact ⟨add_nonneg hD (div_nonneg (sq_nonneg _) hK.le),h.1,h.2,h'.2⟩

end TetrominoDeposition.Cell.PhysicalConfinement
