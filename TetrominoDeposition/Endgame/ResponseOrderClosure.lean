/-
Le Chen. Flat variance from the comparison of two successive intervals. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.ResponseOrderTarget
public import TetrominoDeposition.Endgame.DoubleCurvatureClosure
public import TetrominoDeposition.Endgame.FlatOrderClosure

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Endgame

/-- At all large ages n, the integer scale lies above one and B(2n) ≤ 2B(n). -/
lemma responseOrderScale {S : Shells.Variables.Scales} {v : ℝ → ℝ} (phys : S.Physical v) :
    Doubling.Scale (fun n : ℕ => S.B (n : ℝ)) := by
  have natTop := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [natTop.eventually ((Cell.Direction.grows phys).eventually
    (eventually_ge_atTop 1)), natTop.eventually (flatOrderWindow phys)] with n hn hw
  have hle : (n : ℝ) ≤ 2 * n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨hn, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hw (2 * n) hle le_rfl).2⟩

/-- The response and the covariance are read on the same product measure.
Both uses of the covariance have the radius at the first age. -/
theorem responseOrder.{u,w} : ResponseOrder.{u,w} := by
  intro α ha S v phys tails profiles Ω _ μ D hB ν d hd curv ε e he hee P Q _ _ U V
    cmp rp rq fresh far
  have cube := curv.2.1
  have cov : Doubling.GaussCov d (D.response μ ν) D.B (D.gainCov μ ν) := curv.2.2
  rw [hB] at cube cov rp rq fresh far
  have dbl := doubleCurvature d ε e hd he hee (D.response μ ν) S.B (D.gainCov μ ν)
    (responseOrderScale phys) cov P Q U V cmp rp rq fresh far
  exact flatOrderSupply.{u} α ha S v (D.response μ ν) phys tails profiles cube dbl

end TetrominoDeposition.Endgame
