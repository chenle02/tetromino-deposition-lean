/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.LiftEnds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology symmDiff

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y Z : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j z : ℤ} {W : ℕ}

def endsError (W n : ℕ) (X : Catalogue → ℝ) :=
  ((X ∘ endRows W n) - (X ∘ startRows W n)) -
    ((X ∘ (Prod.fst : Catalogue × Catalogue → Catalogue)) - (X ∘ Prod.snd))

lemma ends_mem (hi : iIndepFun wholeRow μ) (W n : ℕ)
    (hx : MemLp X 2 μ) : MemLp (endsError W n X) 2 (μ.prod μ) :=
  ((hx.comp_measurePreserving (select_mp hi (throughStrip W n))).sub
    (hx.comp_measurePreserving (select_mp hi (throughStrip W (-(n:ℤ)-1))))).sub
      ((hx.comp_measurePreserving measurePreserving_fst).sub
        (hx.comp_measurePreserving measurePreserving_snd))

lemma ends_limit (hi : iIndepFun wholeRow μ) (h : 0 < W) (hx : MemLp X 2 μ) :
    Tendsto (fun n => (ends_mem hi W n hx).toLp _) atTop (𝓝 0) := by
  have ht := (limit_end hi h hx).sub (limit_start hi h hx)
  have hs := ht.sub (tendsto_const_nhds (x :=
    rowLift (μ:=μ) measurePreserving_fst hx - rowLift measurePreserving_snd hx))
  rw [sub_self] at hs
  exact hs

lemma rows_square {A : Type*} [MeasurableSpace A] {P : Measure A}
    {Z : A → ℝ} (hz : MemLp Z 2 P) :
    ‖hz.toLp Z‖^2 = ∫ p, Z p ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hz.coeFn_toLp] with p hp
  rw [Real.inner_apply,hp,pow_two]

end Chord

end TetrominoDeposition.Cell
