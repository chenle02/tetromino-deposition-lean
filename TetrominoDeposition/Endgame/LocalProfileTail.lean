/-
Le Chen. Sum the profile bounds over successive intervals. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalProfile

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

lemma profile_tail (ho : Oscillation μ) (hA : 1 ≤ A) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ B z : ℝ, 1 ≤ B → 1 ≤ z → ∀ y : ℤ,
      μ.real {X | ¬ linearProfile A B z y X} ≤ C*z^(-M) := by
  obtain ⟨K,hK,hm⟩ := ho (2*(M+2)) (by linarith)
  let G := K * (2*(4*A)^2)^(M+2)
  have hg : 0 < G := by unfold G; positivity
  have hw : 0 ≤ ∑' k, oscWeight k := tsum_nonneg fun k => by unfold oscWeight; positivity
  refine ⟨G * (∑' k, oscWeight k) + 1,by positivity,?_⟩
  intro B z hb hz y
  refine (measureReal_mono (outside_cover hA hb hz)).trans ?_
  have one (k : ℕ) : μ.real (oscEvent A B z y k) ≤ G*z^(-M)*oscWeight k := by
    let x := (k:ℝ)+1
    let n := ⌈x*z*B^2⌉₊
    have hx : 1 ≤ x := le_add_of_nonneg_left (by positivity)
    have h1 : 1 ≤ x*z*B^2 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hx hz) (one_le_pow₀ hb)
    have hn : 1 ≤ n := by exact_mod_cast h1.trans (Nat.le_ceil _)
    have hn' : (n:ℝ) ≤ 2*(x*z*B^2) :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ x*z*B^2)).le.trans (by linarith)
    refine (profile_markov (hm n hn y) (by positivity) (Real.sqrt_nonneg n)
      (by positivity : 0 < x*z*B/(4*A))).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (osc_ratio hA hb hx hz hM (Nat.cast_nonneg n) hn') hK.le).trans_eq ?_
    unfold G oscWeight x
    ring
  refine (real_union_series μ _ (weight_sum.mul_left (G*z^(-M))) one).trans ?_
  rw [tsum_mul_left]
  linarith only [show 0 < z ^ (-M) by positivity]

end TetrominoDeposition.Endgame
