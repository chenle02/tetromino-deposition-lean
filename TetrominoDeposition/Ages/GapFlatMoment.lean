/-
Le Chen. A uniform second moment for the flat score on the record scale. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRow
public import TetrominoDeposition.Ages.GapBoxExpTail
public import TetrominoDeposition.Ages.TailMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

def flat (n : ℕ) (ω : Ω) := X.score 0 (Y.time n) 0 0 ω - Y.time n*X.speed 0

include G in
lemma flat_integrable (n : ℕ) : Integrable (Y.flat n) X.law :=
  (X.score_integrable G.line 0 _ 0 0).sub (integrable_const _)

include G in
lemma flat_second :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Integrable (fun ω => Y.flat n ω ^ 2) X.law ∧
      (∫ ω, Y.flat n ω ^ 2 ∂X.law) ≤ (C*Y.B n)^2 := by
  refine ⟨tailMomentConstant G.k (2*G.K)*G.K,
    mul_pos (tailMomentConstant_pos _ _) G.hK,?_⟩
  intro n
  have hB := mul_pos G.hK (G.B_pos (Y.one n))
  have ht (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | z*(G.K*Y.B n) < |Y.flat n ω|} ≤ 2*G.K*Real.exp (-G.k*z) := by
    have h := G.box_max_tail (Y.one n) {0} (Finset.singleton_nonempty _)
      (by
        intro i hi j hj
        rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hj,sub_self]
        exact (G.W_pos (Y.one n)).le) z hz
    simpa only [boxMax,Finset.sup'_singleton,flat,abs_div,abs_of_pos hB,lt_div_iff₀ hB] using h
  obtain ⟨_,hi,_,hu⟩ := tail_moments (Y.flat_integrable G n).abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) G.hk hB ht
  rw [mul_assoc _ G.K]
  simpa only [sq_abs] using And.intro hi hu

end GapRow

end Diagram

end TetrominoDeposition.Ages
