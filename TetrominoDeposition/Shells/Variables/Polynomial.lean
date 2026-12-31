/-
Le Chen. One polynomial, fixed before site size, cost allowance and accuracy. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.Eventual

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

/-- The two constants can depend on the time window, the minimum
time difference and the chosen setup. Neither depends on K or A. -/
lemma constants (D : Setup) (hh : 1 ≤ H) (hg : 0 < gap) :
    ∃ R C : ℝ, 1 ≤ R*C ∧ ∀ K A : ℝ, 1 ≤ K → 1 ≤ A →
      let M := R*(1+K+A)
      Bounds D H K gap M C ∧ Margin D M ∧ A ≤ M := by
  let C := max (D.J*(2*H)) (1/gap)
  have ht : D.J*(2*H) ≤ C := le_max_left _ _
  have h₁ : 1 ≤ C*gap := (div_le_iff₀ hg).mp (le_max_right _ _)
  have hc : 1 ≤ C := by
    have h := le_mul_of_one_le_left (by linarith : 0 ≤ 2*H) (by linarith [D.shrink] : 1 ≤ D.J)
    linarith only [hh,h,ht]
  obtain ⟨R,hR,h'⟩ := ((eventually_ge_atTop (2*C)).and
    ((eventually_ge_atTop (minimumSize D)).and
      ((eventually_ge_atTop (2+40*D.F.C*D.J)).and
        ((eventually_ge_atTop ((2:ℝ)^(D.N-1)*D.J)).and (eventually_ge_atTop 64))))).exists
  have hm : Margin D R := ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2⟩
  refine ⟨R,C,one_le_mul_of_one_le_of_one_le hm.one hc,?_⟩
  intro K A hk ha
  have hs : 1 ≤ 1+K+A := by linarith
  have hu := le_mul_of_one_le_right hm.pos.le hs
  refine ⟨⟨hh,hk,hg,ht,h₁,?_⟩,hm.weaken hu,?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul hR (by linarith : K ≤ 1+K+A) (zero_le_one.trans hk) hm.pos.le
  · exact (show A ≤ 1+K+A by linarith).trans
      (le_mul_of_one_le_left (zero_le_one.trans hs) hm.one)

lemma polynomial_eq (D : Setup) (R C K A : ℝ) :
    account D (R*C)*(1+K+A)^(D.k+2) = account D (R*(1+K+A)*C) := by
  unfold account
  rw [← mul_pow,mul_right_comm]

end TetrominoDeposition.Shells.Variables
