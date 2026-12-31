/-
Le Chen. L:word-projection. A common rate and its lower bound. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjection.Projection

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing

open MeasureTheory ProbabilityTheory Graphical TetrominoDeposition.Ring

lemma Test.normalize {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    {fast : List (Letter L)} {σ : ℝ} (P : Finset (ZMod L)) (hm : 0 < fast.length)
    (h : Test.ticket μ (L/1024) fast / ((L/1024+fast.length : ℕ) : ℝ) ≤ 312 * (L:ℝ) * σ) :
    wordProbability μ P fast / (312*tau*(L:ℝ)^2) ≤ σ := by
  let D := (fast.map fun a => μ.real {a.2}).prod
  have hd : 0 ≤ D := by
    apply List.prod_nonneg
    intro v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    exact measureReal_nonneg
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have ht : 0 < tau := by norm_num [tau]
  have hc : tau ^ (fast.length - 1) / (fast.length.factorial:ℝ) / L * D ≤
      312 * (L:ℝ) * σ := by
    refine (mul_le_mul_of_nonneg_right (Test.enough (L := L) hm) hd).trans ?_
    rw [div_mul_eq_mul_div,mul_assoc]
    exact h
  have exp_bound : Real.exp (-(P.card : ℝ)*tau) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) ht.le)
  have pow : tau^fast.length = tau^(fast.length-1)*tau := by
    rw [← pow_succ,Nat.sub_add_cancel hm]
  calc
    _ ≤ (tau^fast.length / (fast.length.factorial : ℝ) * D) / (312*tau*(L:ℝ)^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hd
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) exp_bound) (by positivity)
    _ = (tau^(fast.length - 1) / (fast.length.factorial : ℝ) / L * D) / (312*L) := by
      rw [pow]
      field_simp
    _ ≤ σ := (div_le_iff₀ (by positivity : 0 < 312*(L:ℝ))).mpr (by rwa [mul_comm σ])

theorem wordProjection.{u} : WordProjection.{u} := by
  intro L _ μ _ ha hp
  obtain ⟨π,hs,_⟩ := invariant_exists ha hp
  have : IsProbabilityMeasure π := hs.1.1
  refine ⟨_,lagRate_nonneg ha hp hs,fun _ _ _ _ _ h => (origin_rate ha hp hs h).2,?_⟩
  intro fast slow S P W hi _
  exact Test.normalize P W.1 (Test.projected ha W hi
    (origin_rate ha hp hs (stream_iid L μ)).2)

end TetrominoDeposition.FiniteRing
