/-
Le Chen. T:sh-order, I13e–g. D1, the two successive budgets for changed panels. Book,
Chapter 20. Adapts Sh.AnchorCrossings.AnalyticBudget.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.AnalyticBase

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.Crossing.Analytic

open Shells
open Variables (Scales)
open Interior (exitError)
open Lines (LogBound)

variable {S : Scales} {g : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {q C : ℝ} {k : ℕ}
  (A : Analytic S g Φ q C k) {Dbox C₀ : ℝ} {u : ℕ → ℝ}

include A

/-- One level costs at most a power of the logarithm even after allowing
for the density of the changed law. -/
theorem next_level (hDb : 1 ≤ Dbox) (hC₀ : 1 ≤ C₀)
    (hu : ∀ K, 1 ≤ u K) (hu' : LogBound u)
    {H : ℕ → ℝ} (hH : ∀ K, 0 ≤ H K) (hH' : LogBound H) :
    ∃ R : ℕ → ℝ, LogBound R ∧ ∀ K, H K ≤ R K ∧
      exitError S (Dbox+1) C (u K + C₀*(H K)^2) k + 3 ≤ R K := by
  let w := fun K => u K + C₀*(H K)^2
  have hc := zero_le_one.trans hC₀
  have hw K : 1 ≤ w K := le_add_of_le_of_nonneg (hu K) (by positivity)
  have hw' : LogBound w :=
    hu'.add ((LogBound.const C₀).mul (hH'.pow hH 2) fun _ => sq_nonneg _)
  have hD : 0 < Dbox+1 := by linarith
  let E := fun K => exitError S (Dbox+1) C (w K) k
  have hE : LogBound E := Lines.error_log A.phys k (fun _ => hD.le)
    (fun K => zero_le_one.trans (hw K)) hw' (LogBound.const _)
  refine ⟨fun K => H K+(E K+3),hH'.add (hE.add (LogBound.const 3)),fun K => ?_⟩
  have h : 0 < E K := Interior.exit_error_pos A.phys hD (hw K) A.hC
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (hH K)⟩

/-- The two savings depend successively on the preceding budget. The
upper bound for the last budget uses a single real coefficient and exponent. -/
theorem budgets (hDb : 1 ≤ Dbox) (hC₀ : 1 ≤ C₀) (hu : ∀ K, 1 ≤ u K) (hu' : LogBound u) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ K : ℕ, 1 ≤ K → ∃ b : Budget,
      b.L = C₀*Real.log (2*K:ℝ)^C₀ ∧ b.H false ≤ b.R₁ ∧ b.H true ≤ b.R₂ ∧
      b.R₂ ≤ M*(1+Real.log (2*K:ℝ))^M ∧
      ∀ i : Bool, exitError S (Dbox+1) C (u K + C₀*(b.H i)^2) k + 3 ≤ b.R i := by
  let L := fun K : ℕ => C₀*Real.log (2*K:ℝ)^C₀
  have hc := zero_le_one.trans hC₀
  have hlog (K : ℕ) : 0 ≤ Real.log (2*K:ℝ) := by
    rcases K.eq_zero_or_pos with rfl | h
    · simp
    have : (1:ℝ) ≤ K := by exact_mod_cast h
    exact Real.log_nonneg (by linarith)
  have hL : LogBound L := by
    refine ⟨⌈C₀⌉₊,C₀,hc,fun K hK => mul_le_mul_of_nonneg_left ?_ hc⟩
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow (hlog K) (le_add_of_nonneg_left zero_le_one) hc).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (Lines.log_one hK) (Nat.le_ceil C₀)
  have hL₀ K : 0 ≤ 1 + L K :=
    add_nonneg zero_le_one (mul_nonneg hc (Real.rpow_nonneg (hlog K) _))
  have h₁ := ((LogBound.const 1).add hL).pow hL₀ 2
  obtain ⟨R₁,hr₁,hR₁⟩ := A.next_level hDb hC₀ hu hu'
    (fun K => sq_nonneg (1+L K)) h₁
  have hr₁₀ K := (sq_nonneg _).trans (hR₁ K).1
  have h₂ := (LogBound.const 20).mul hr₁ hr₁₀
  obtain ⟨R₂,⟨m,B,hB,hbound⟩,hR₂⟩ := A.next_level hDb hC₀ hu hu'
    (fun K => mul_nonneg (by norm_num : (0:ℝ) ≤ 20) (hr₁₀ K)) h₂
  let M := 1+B+(m:ℝ)
  have hm := Nat.cast_nonneg (α := ℝ) m
  refine ⟨M,by unfold M; linarith,fun K hK => ⟨⟨L K,R₁ K,R₂ K⟩,rfl,
    (hR₁ K).1,(hR₂ K).1,(hbound K hK).trans ?_,?_⟩⟩
  · have h := Lines.log_one hK
    rw [← Real.rpow_natCast]
    exact mul_le_mul (by unfold M; linarith)
      (Real.rpow_le_rpow_of_exponent_le h (by unfold M; linarith))
      (Real.rpow_nonneg (zero_le_one.trans h) _) (by unfold M; positivity)
  · rintro (_ | _)
    · exact (hR₁ K).2
    · exact (hR₂ K).2

end TetrominoDeposition.Sh.Upright.Crossing.Analytic
