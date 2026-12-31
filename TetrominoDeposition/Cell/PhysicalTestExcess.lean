/-
Le Chen. Three tests at zero slope in physical units. Book, Chapters 14, 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestSuffix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Ages Shells.Variables

namespace PhysicalTest

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω)

lemma upper (hg : ∀ᵐ ω ∂X.law, good (X.N ω)) (t : Time)
    (h K z : ℝ) (i j : ℤ) :
    X.law.real (testExcess X.N X.B (speedV X 0) t h K z i j) ≤
      X.law.real (X.excess 0 (duration X t) (X.d*h) (X.d*K) 0 (duration X t) z i j) := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hg] with ω hn
  rintro ⟨r,hr,y,hy,x,q,hq,hz⟩
  obtain ⟨k,hk,hs⟩ := realized X hr hn hq
  refine ⟨duration X (t-r), ⟨duration_nonneg _ _,duration_le X tsub_le_self⟩,
    y,hy,x,_,hs,?_⟩
  rw [suffix_scale X hr, mul_left_comm, mul_lt_mul_iff_right₀ X.d_pos]
  exact hz.trans_le (add_le_add (sub_le_sub (by exact_mod_cast hk) le_rfl) le_rfl)

end PhysicalTest

end TetrominoDeposition.Cell
