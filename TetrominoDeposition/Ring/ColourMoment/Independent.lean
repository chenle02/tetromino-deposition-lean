/-
Le Chen. A fourth norm estimate within one colour. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ColourMoment.Scalar
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.ColourMoment

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S Y : Ω → ℝ}

lemma cubic_zero (hS : MemLp S 4 P) (hY : MemLp Y 4 P) (hi : IndepFun S Y P)
    (hz : (∫ ω, Y ω ∂P) = 0) : (∫ ω, (S ω)^3 * Y ω ∂P) = 0 := by
  have h : IndepFun (fun ω => (S ω)^3) Y P :=
    hi.comp (φ := fun x : ℝ => x^3) (ψ := id) (by fun_prop) measurable_id
  rw [h.integral_fun_mul_eq_mul_integral
    ((hS.aestronglyMeasurable.aemeasurable.pow_const (3:ℕ)).aestronglyMeasurable)
    hY.aestronglyMeasurable, hz, mul_zero]

/-- Add variables in any order. The new term is independent of the
previous sum within this colour. Only the new term needs to be centred. -/
lemma sum_sq {ι : Type*} (X : ι → Ω → ℝ) (hi : iIndepFun X P)
    (hm : ∀ i, MemLp (X i) 4 P) (hz : ∀ i, (∫ ω, X i ω ∂P) = 0)
    (s : Finset ι) :
    lpNorm (∑ i ∈ s, X i) 4 P ^ 2 ≤ 4 * ∑ i ∈ s, lpNorm (X i) 4 P ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hd := hi.indepFun_finsetSum_of_notMem₀
      (fun j => (hm j).aestronglyMeasurable.aemeasurable) h
    have hs : MemLp (∑ j ∈ s, X j) 4 P := memLp_finsetSum' _ (fun j _ => hm j)
    have ht := scalar hs (hm i) (cubic_zero hs (hm i) hd (hz i))
    rw [Finset.sum_insert h, Finset.sum_insert h, add_comm (X i)]
    linarith only [ih, ht]

lemma colour_sum {ι : Type*} (X : ι → Ω → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hm : ∀ i, MemLp (X i) 4 P) (hz : ∀ i, (∫ ω, X i ω ∂P) = 0)
    (hn : ∀ i, lpNorm (X i) 4 P ≤ h) (s : Finset ι)
    (hi : iIndepFun (fun i : ↥s => X i.val) P) :
    MemLp (∑ i ∈ s, X i) 4 P ∧
    lpNorm (∑ i ∈ s, X i) 4 P ≤ 2 * h * Real.sqrt s.card := by
  refine ⟨memLp_finsetSum' _ (fun i _ => hm i), ?_⟩
  have hb := sum_sq (fun i : ↥s => X i.val) hi (fun i => hm i.val)
    (fun i => hz i.val) Finset.univ
  rw [Finset.sum_coe_sort s X, Finset.sum_coe_sort s (fun i => lpNorm (X i) 4 P ^ 2)] at hb
  have ht : (∑ i ∈ s, lpNorm (X i) 4 P ^ 2) ≤ ∑ _i ∈ s, h^2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hn i) _
  rw [Finset.sum_const, nsmul_eq_mul] at ht
  apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [hb, ht]

end TetrominoDeposition.Ring.ColourMoment
