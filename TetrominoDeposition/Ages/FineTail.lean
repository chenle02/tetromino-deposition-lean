/-
Le Chen. Replacing the speed by the mean on a full piece. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FineTailCover
public import TetrominoDeposition.Ages.RestartSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

/-- Combine the unpenalized and fully penalized rewards with weights
Q-b and b. The latter also carries the cost of changing the centre. -/
lemma fine_tail_split {Q z D b l m V q d : ℝ} (hQ : 4 ≤ Q) (hz : 1 ≤ z)
    (hD : 0 < D) (hb : 0 < b) (hb' : b ≤ 1) (hm : V-m ≤ D)
    (he : z*(b*D) < q - m + (l*b/Q)/2*d) :
    z*(b/2*D) < q - m ∨ z*Q/4*D < q - V + l/2*d := by
  have hQ' : 0 < Q := by linarith only [hQ]
  have hz' := zero_lt_one.trans_le hz
  have he' := mul_lt_mul_of_pos_left he hQ'
  have hid : Q*((l*b/Q)/2*d) = l*b*(d/2) := by
    rw [show Q*((l*b/Q)/2*d) = Q*(l*b/Q)*(d/2) by ring,mul_div_cancel₀ _ hQ'.ne']
  rw [mul_add,hid] at he'
  have hc : V-m ≤ z*Q/4*D := by
    have h₁ := le_mul_of_one_le_left hQ'.le hz
    exact hm.trans (le_mul_of_one_le_left hD.le (by linarith only [h₁,hQ]))
  by_contra hbad
  obtain ⟨h₁,h₂⟩ := not_or.mp hbad
  have hs : (Q-b)*(q-m) ≤ Q*(z*(b/2*D)) :=
    (mul_le_mul_of_nonneg_left (le_of_not_gt h₁)
      (by linarith only [hb',hQ] : 0 ≤ Q-b)).trans
        (mul_le_mul_of_nonneg_right (sub_le_self Q hb.le) (by positivity))
  linarith only [he',hs,mul_le_mul_of_nonneg_left (add_le_add (le_of_not_gt h₂) hc) hb.le]

lemma fine_tail_exp {z : ℝ} (hz : 6 ≤ z) :
    Real.exp (-z) + Real.exp 6 * Real.exp (-(2*z)) ≤ Real.exp 6 * Real.exp (-z) := by
  have he : Real.exp 6 * Real.exp (-(2*z)) ≤ Real.exp (-z) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hz]
  refine (add_le_add le_rfl he).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 6]) (Real.exp_pos _).le

lemma fine_tail {k K : ℝ} (hc : 0 < k) (hK : 0 < K) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r l D ξ b : ℝ}, X.KernelInput → X.Tails k K u r l D ξ →
      0 < r → 0 < l → 0 < D → 0 < b → b ≤ 1 → r*X.speed u-X.mean r u ≤ D →
      (∀ z : ℝ, 1 ≤ z → ∀ F : Finset ℤ, (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ Q*(D/l)) →
        X.law.real {ω | ∃ y ∈ F, z*(b/2*D) < X.score 0 r u y ω - X.mean r u} ≤ Real.exp (-z)) →
      X.FullTail u r (l*b/Q) ξ (b*D) (X.mean r u/r) := by
  obtain ⟨Q,hQ,hfar⟩ := fine_tail_cover.{v} hc hK
  refine ⟨Q,by linarith only [hQ],?_⟩
  intro Ω _ X u r l D ξ b hk ht hr hl hD hb hb' hm hs a ha z F hF
  rcases le_or_gt z 6 with hz | hz
  · exact X.trivial_exp_bound hz _
  have hz' : 1 ≤ z := by linarith only [hz]
  have hQ' : 0 < Q := by linarith only [hQ]
  rw [show b*D/(l*b/Q) = Q*(D/l) by field_simp] at hF
  have hbound := (measureReal_union_le _ _).trans ((add_le_add (hs z hz' F hF)
    (hfar hk ht hr.le hl hD z hz' F hF)).trans (fine_tail_exp hz.le))
  rw [spread_law hk ha le_rfl hr.le u F (fun x y q =>
    z*(b*D) < q - r*(X.mean r u/r) + (l*b/Q)/2*|(x:ℝ)-y-ξ*r|)]
  refine le_trans ?_ hbound
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω
  rintro ⟨y,hy,x,q,hq,he⟩
  rw [mul_div_cancel₀ _ hr.ne'] at he
  rcases fine_tail_split hQ hz' hD hb hb' hm he with h₁ | h₂
  · exact .inl ⟨y,hy,h₁.trans_le (sub_le_sub (hq.le_score hω.1 hω.2) le_rfl)⟩
  · exact .inr ⟨y,hy,x,q,hq,h₂⟩

end TetrominoDeposition.Ages.Diagram
