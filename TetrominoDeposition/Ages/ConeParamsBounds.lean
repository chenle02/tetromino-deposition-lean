/-
Le Chen. Deterministic estimates for the two parts of the cone bound. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FractionDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {n t U ε β A B W Q r D d L F : ℝ}

lemma cone_params_time (hε : 0 < ε) (hW : 0 < W) (hr : 0 < r) (hD : 0 < D)
    (hQ : D ≤ Q*r) (hn : 2*W ≤ n) (ht : 1 ≤ t) (ht' : 2*W*Q ≤ t)
    (he : 3*W/ε ≤ t) (hd : d = D/t) :
    W*(r/n+d) ≤ r ∧ W*d ≤ ε*D/3 := by
  have hn' : 0 < n := (by positivity : 0 < 2*W).trans_le hn
  have ht₀ := zero_lt_one.trans_le ht
  have h₁ : W*(r/n) ≤ r/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hn']
    linarith only [mul_le_mul_of_nonneg_right hn hr.le]
  have h₂ : W*d ≤ r/2 := by
    rw [hd,← mul_div_assoc,div_le_iff₀ ht₀]
    linarith only [mul_le_mul_of_nonneg_left hQ hW.le,mul_le_mul_of_nonneg_right ht' hr.le]
  refine ⟨by linarith only [h₁,h₂],?_⟩
  rw [hd,← mul_div_assoc,div_le_iff₀ ht₀]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp he) hD.le]

lemma cone_params_suffix (hA : 0 < A) (hB : 0 < B)
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hD : 0 < D) (hL : 0 < L) (hd : d = D/t)
    (hcost : D/L ≤ 2*n/β)
    (he : 2*B*(1+4*A/β)*n*Real.exp (-(ε/(6*A))*t) ≤ ε/2) :
    2*B*(1+2*A*d/L)*Real.exp (-((ε*D/3)/(2*A*d))) ≤ ε/2 := by
  have ht₀ := zero_lt_one.trans_le ht
  have hx : (ε*D/3)/(2*A*d) = ε/(6*A)*t := by
    rw [hd]
    field_simp
    ring
  have hr : 2*A*d/L ≤ 4*A/β*n := by
    have hle : d ≤ D := hd.trans_le (div_le_self hD.le ht)
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hle hL.le).trans hcost) (by positivity : 0 ≤ 2*A)).trans_eq ?_
    ring
  rw [hx,← neg_mul]
  refine le_trans ?_ he
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [mul_assoc (2*B)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hn,hr]) (by positivity)

lemma cone_params_prefix (hε : 0 < ε) (hD : 0 < D) (hL : 0 < L) (hU : 0 < U)
    (hcost : D/L ≤ 2*n/β) (hu : 16*(3/ε+2*n/β)/ε ≤ U) (hF : F ≤ D/U) :
    8*(1/(ε*D/3)+1/L)*F ≤ ε/2 := by
  calc
    _ ≤ 8*(1/(ε*D/3)+1/L)*(D/U) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = 8*(3/ε+D/L)/U := by field_simp
    _ ≤ 8*(3/ε+2*n/β)/U :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hcost) (by norm_num)) hU.le
    _ ≤ ε/2 := by
      rw [div_le_iff₀ hU]
      linarith only [(div_le_iff₀ hε).mp hu]

end TetrominoDeposition.Ages.Diagram
