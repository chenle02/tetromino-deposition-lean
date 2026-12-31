/-
Le Chen. Fitting the strict upper scale and the failure budgets. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.JoinThree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

lemma pay_tail {G r ε : ℝ} (hG : 0 < G) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, G * Real.exp (-(r*j)) ≤ ε := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((-Real.log (ε/G))/r))
  filter_upwards [h] with j hj
  have hu : -(r*(j:ℝ)) ≤ Real.log (ε/G) := by linarith only [(div_le_iff₀ hr).mp hj]
  rw [mul_comm,← le_div_iff₀ hG]
  exact (Real.exp_le_exp.mpr hu).trans_eq (Real.exp_log (by positivity))

/-- The strict exponent gives a spare factor of two in the
allowable displacement, to absorb integer rounding. -/
lemma route_growth {R b : ℝ} (hb : b < 1/2) :
    ∀ᶠ j : ℕ in atTop, 2*(R*(2*(2:ℝ)^j)^b)^2 ≤ 2^j := by
  have hd : 0 < 1-(b+b) := by linarith only [hb]
  have ht := (tendsto_rpow_atTop hd).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(R*(2:ℝ)^b)^2))] with j hj
  let k := (2:ℝ)^j
  have hk : 0 < k := by unfold k; positivity
  change 2*(R*(2:ℝ)^b)^2 ≤ k^(1-(b+b)) at hj
  rw [Real.rpow_sub hk,Real.rpow_one] at hj
  change 2*(R*(2*k)^b)^2 ≤ k
  rw [Real.mul_rpow zero_le_two hk.le,← mul_assoc,mul_pow,← mul_assoc,
    sq (k^b),← Real.rpow_add hk]
  exact (le_div_iff₀ (by positivity)).mp hj

lemma choose_level {t₀ a b K p R ε : ℝ} (hK : 1 ≤ K) (hp : 1 ≤ p) (hR : 1 ≤ R)
    (ha : 0 < a) (hb : b < 1/2) (he : 0 < ε) :
    ∃ (j : ℕ) (u : ℝ), 1 ≤ u ∧ t₀ ≤ 2^j ∧ K*u^p ≤ 2^j ∧
      32*K*R*u^p ≤ ((2:ℝ)^j)^a ∧ 2*(R*(2*(2:ℝ)^j)^b)^2 ≤ 2^j ∧
      12*K * (4^j * Real.exp (-u)) ≤ ε := by
  obtain ⟨J,hJ⟩ := rates (r:=1) hK hp hR ha zero_lt_one t₀
  obtain ⟨j,hj,hg,ht⟩ := ((eventually_ge_atTop J).and ((route_growth (R:=R) hb).and
    (pay_tail (by positivity : 0 < 12*K) zero_lt_one he))).exists
  obtain ⟨u,hu,ht₀,hk,hs,hl,_⟩ := hJ j hj
  exact ⟨j,u,hu,ht₀,hk,hs,hg,(mul_le_mul_of_nonneg_left hl (by positivity)).trans ht⟩

end TetrominoDeposition.Ring.Passages
