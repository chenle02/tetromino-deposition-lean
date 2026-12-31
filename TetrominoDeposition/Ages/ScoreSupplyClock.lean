/-
Le Chen. Physical time and the incoming mean on the initial sticky slab. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyTarget
public import TetrominoDeposition.Ages.SlabCut
public import TetrominoDeposition.Cell.VelocityClosure
public import TetrominoDeposition.Cell.ConcentrationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

abbrev raw (X : Diagram Ω) (p u : ℝ) :=
  scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 (X.physical p)

abbrev avg (X : Diagram Ω) (p u : ℝ) := ∫ ω, raw X p u ω ∂X.law

lemma window (X : Diagram Ω) (p : ℝ) : X.slab 0 p = initialWindow (X.physical p) := by
  apply Subtype.ext
  simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]

lemma clock (X : Diagram Ω) (hp : 0 ≤ p) : (X.physical p : ℝ) = p / X.d^2 := by
  rw [Diagram.physical, Real.coe_toNNReal _ (div_nonneg hp X.pos.le), Diagram.d,
    Real.sq_sqrt X.pos.le]

lemma raw_int (X : Diagram Ω) (p u : ℝ) : Integrable (raw X p u) X.law :=
  fromZero_int (cell_inputs X.clocks) .output _ _ _

lemma original (X : Diagram Ω) (p u : ℝ) :
    X.score 0 p u 0 = fun ω => X.d * raw X p u ω - X.drift * p := by
  funext ω
  rw [Diagram.score, window]
  rfl

lemma score_int (X : Diagram Ω) (p u : ℝ) : Integrable (X.score 0 p u 0) X.law := by
  rw [original]
  exact ((raw_int X p u).const_mul X.d).sub (integrable_const _)

lemma mean_eq (X : Diagram Ω) (p u : ℝ) :
    X.mean p u = X.d * avg X p u - X.drift * p := by
  rw [Diagram.mean, original, integral_sub ((raw_int X p u).const_mul X.d)
    (integrable_const _), integral_const_mul, integral_const]
  simp [avg]

lemma centered (X : Diagram Ω) (p u : ℝ) (ω : Ω) :
    X.score 0 p u 0 ω - X.mean p u = X.d * (raw X p u ω - avg X p u) := by
  rw [mean_eq, original]
  ring

lemma avg_zero (X : Diagram Ω) (u : ℝ) : avg X 0 u = 0 := by
  have lo := mean_ge_time (cell_inputs X.clocks) .output (u / X.d) 0 (X.physical 0)
  have hi := mean_le_time (cell_inputs X.clocks) .output (u / X.d) 0 (X.physical 0)
  rw [clock X le_rfl, zero_div] at lo hi
  rw [mul_zero] at hi
  exact le_antisymm hi lo

end TetrominoDeposition.Ages.ScoreSupply
