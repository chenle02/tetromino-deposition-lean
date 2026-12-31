/-
Le Chen. Fixing the duration fraction before the mean deviation threshold. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ConeParamsBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Ages.Diagram

lemma cone_params {θ ε β A B W Q : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hβ : 0 < β)
    (hA : 0 < A) (hB : 0 < B) (hW : 0 < W) (hQ : 1 ≤ Q) :
    ∃ n : ℕ, ∃ U : ℝ, 1 ≤ n ∧ 1 ≤ U ∧ ∀ {r D d l w F : ℝ},
      0 < r → 0 < D → 0 < l → 0 < w → D ≤ Q*r → U ≤ D →
      d = D/(n:ℝ)^θ → D ≤ n*(l*w) → F ≤ D/U →
      (n:ℝ) ≤ r ∧ W*(r/n+d) ≤ r ∧ W*d ≤ ε*D/3 ∧
      2*B*(1+2*A*d/((β*l/2)*w))*Real.exp (-((ε*D/3)/(2*A*d))) ≤ ε/2 ∧
      8*(1/(ε*D/3)+1/((β*l/2)*w))*F ≤ ε/2 := by
  apply Eventually.exists (f := atTop)
  have hw' : ∀ᶠ n : ℕ in atTop, 2*W ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1,hw',fraction_increase hθ (2*W*Q),
    fraction_increase hθ (3*W/ε),fraction_decay hθ (by positivity : 0 < ε/(6*A))
      (half_pos hε) (2*B*(1+4*A/β))] with n hn hWn ht he htail
  let U := max 1 (max (Q*n) (16*(3/ε+2*n/β)/ε))
  have hu : 1 ≤ U := le_max_left _ _
  have hqn : Q*n ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hcost : 16*(3/ε+2*n/β)/ε ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have ht' := Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ)) hθ.le
  refine ⟨U,hn,hu,?_⟩
  intro r D d l w F hr hD hl hw hq hU hd hs hF
  have hnr := le_of_mul_le_mul_left (hqn.trans (hU.trans hq)) (zero_lt_one.trans_le hQ)
  have hL : 0 < (β*l/2)*w := by positivity
  have hp : D/((β*l/2)*w) ≤ 2*n/β := by
    rw [div_le_div_iff₀ hL hβ]
    linarith only [mul_le_mul_of_nonneg_right hs hβ.le]
  obtain ⟨h₁,h₂⟩ := cone_params_time hε hW hr hD hq hWn ht' ht he hd
  exact ⟨hnr,h₁,h₂,cone_params_suffix hA hB (by exact_mod_cast hn) ht' hD hL hd hp htail,
    cone_params_prefix hε hD hL (zero_lt_one.trans_le hu) hp hcost hF⟩

end TetrominoDeposition.Ages.Diagram
