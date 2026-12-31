/-
Le Chen. An independent upper bound for the gain outside the near sites. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.Radius
public import TetrominoDeposition.Ring.GainBounds
public import TetrominoDeposition.Ring.DeleteRank

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

def insertionCost (z : Stream L) (j : ℕ) :=
  massHeight (height z (j+1)) - massHeight (height z j)

def risk (z : Stream L) (j i : ℕ) (x : ZMod L) :=
  Real.exp (depth .output (slice (fun k => (z k).1) (j+1) i) x) / Real.exp (threshold L i)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma cost_indep (h : IID P (letterLaw L μ) Z) (j i : ℕ) (x : ZMod L) :
    IndepFun (fun ω => insertionCost (Z ω) j) (fun ω => risk (Z ω) j i x) P := by
  let F := fun u : Fin (j+1) → Letter L =>
    massHeight (run (List.ofFn u) 0) - massHeight (run (List.ofFn fun t : Fin j => u t.castSucc) 0)
  let G := fun z : Stream L =>
    depth .output (slice (fun k => (z k).1) 0 i) x
  let H := fun k : ℕ => Real.exp k / Real.exp (threshold L i)
  have mg : Measurable G := (slice_depth_meas .output 0 i x).comp
    (Measurable.of_eval fun _ => (measurable_pi_apply _).fst)
  have he := (h.strip (j+1)).comp (measurable_of_countable F)
    ((measurable_of_countable H).comp mg)
  simpa only [F,H,G,insertionCost,risk,height,comp_def,slice,later,zero_add,
    prefix_list,Fin.val_castSucc] using he

lemma cost_mean (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (j : ℕ) :
    Integrable (fun ω => insertionCost (Z ω) j) P ∧
      (∫ ω, insertionCost (Z ω) j ∂P) ≤ 4 * (L : ℝ) :=
  ⟨(prefix_integrable h (j+1) massHeight).sub' (prefix_integrable h j massHeight),
    (increment_difference h h j).symm.trans_le (increment_bounds ha h j).2⟩

lemma risk_mean (h : IID P (letterLaw L μ) Z) (j i : ℕ) (x : ZMod L) :
    Integrable (fun ω => risk (Z ω) j i x) P ∧
      (∫ ω, risk (Z ω) j i x ∂P) ≤ 1 / (16*(L:ℝ)^2) := by
  obtain ⟨hi,hb⟩ := (count_depth h.anchors .output (j+1) i x).2.2
  refine ⟨hi.div_const _,?_⟩
  unfold risk
  rw [integral_div]
  exact (div_le_div_of_nonneg_right hb (Real.exp_pos _).le).trans (threshold_exp L i)

def tailCost (z : Stream L) (j i : ℕ) :=
  ∑ x : ZMod L, insertionCost z j * risk z j i x

lemma tail_mean (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (j i : ℕ) :
    Integrable (fun ω => tailCost (Z ω) j i) P ∧ (∫ ω, tailCost (Z ω) j i ∂P) ≤ 1/4 := by
  let F := fun x ω => insertionCost (Z ω) j * risk (Z ω) j i x
  obtain ⟨hc,bc⟩ := cost_mean ha h j
  have hi (x) (_ : x ∈ Finset.univ) : Integrable (F x) P :=
    (cost_indep h j i x).integrable_mul hc (risk_mean h j i x).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold tailCost
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ _x : ZMod L, 4 * (L:ℝ) * (1 / (16*(L:ℝ)^2)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨hr,br⟩ := risk_mean h j i x
      dsimp only [F]
      rw [(cost_indep h j i x).integral_fun_mul_eq_mul_integral
        hc.aestronglyMeasurable hr.aestronglyMeasurable]
      exact mul_le_mul bc br (integral_nonneg fun _ => div_nonneg (Real.exp_pos _).le
        (Real.exp_pos _).le) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
      have hl : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
      field_simp
      ring

end TetrominoDeposition.Ring
