/-
Le Chen. Comparison with one flat value, including the clipped default. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.DriftGeometry

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

open Gaussian

def spread {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (w t : Time) (z b ζ : ℝ) (ω : Ω) : ℝ :=
  |oscillation (stripRadius ζ b) ⌊z⌋ (slabFlat N M w t ω)| / b

variable {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits} {w t : Time}
  {z z' b ζ v₀ K Y : ℝ}

lemma clipped_cost (hK : 0 < K) (x : ℝ) : -K ≤ x + x^2 / K := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hK]
  nlinarith only [sq_nonneg (x+K),sq_nonneg x,sq_nonneg K]

lemma strip_comparison {ω : Ω} (hg : good (N ω))
    (hb : 0 < b) (hK : 0 < K) (hw : 1 < ζ*b^2)
    (hz : z' = z ∨ z' = z + (⌈9*ζ*b^2⌉ : ℤ))
    (hy : IsGreatest (physicalStripValues (N ω) (marks (M ω)) w t z' v₀ b ζ K) Y) :
    let Z := slabZ N M w t v₀ b ⌊z⌋ ω
    (-K ≤ Y) ∧ Y ≤ Z + (spread N M w t z b ζ ω + Z^2/K) := by
  intro Z
  refine ⟨hy.2 (mem_insert _ _),?_⟩
  have hD : 0 ≤ spread N M w t z b ζ ω := by unfold spread; positivity
  rcases hy.1 with rfl|⟨x,y,q,cs,hr,hs,rfl⟩
  · exact (clipped_cost hK Z).trans
      (add_le_add le_rfl (le_add_of_nonneg_left hD))
  · obtain ⟨hl,hu⟩ := strip_inside hw hz (strip_start hr hs)
    have ho := SpatialOscillation.inside (slabFlat N M w t ω) hl hu
    have he := (le_abs_self _).trans (ho.trans (le_abs_self _))
    have hq := weight_le_slab (M := M) hg hr
    refine le_trans ?_ (add_le_add le_rfl (le_add_of_nonneg_right
      (show 0 ≤ Z^2/K by positivity)))
    unfold Z slabZ spread
    rw [← add_div, div_le_div_iff_of_pos_right hb]
    linarith only [hq,he]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}

lemma spread_bound {C : ℝ} (hm : MarkedClocks α P N M)
    (hb : 0 < b) (hC : 0 < C) (hw : 1 < ζ*b^2)
    (ho : ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
      Endgame.Moment P (fun ω => oscillation n j (PhysicalExcess.gridFlat N M t ω))
        1 C (Real.sqrt n)) :
    Integrable (spread N M w t z b ζ) P ∧
      (∫ ω, spread N M w t z b ζ ω ∂P) ≤ C * Real.sqrt (16*ζ) := by
  obtain ⟨hn,hR⟩ := strip_radius hw
  obtain ⟨hi,he⟩ := slab_osc (w := w) hm (ho _ hn ⌊z⌋)
  refine ⟨hi.div_const b,?_⟩
  unfold spread
  rw [integral_div,div_le_iff₀ hb,mul_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact (Real.sqrt_le_sqrt hR).trans_eq (by rw [Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq hb.le])

end TetrominoDeposition.Cell.PhysicalConfinement
