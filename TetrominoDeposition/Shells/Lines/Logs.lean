/-
Le Chen. The numbers L_K, H₁, R₁, H₂, R₂. Each is chosen from those before it, and all
are at most powers of log(2K). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Count
public import TetrominoDeposition.Shells.Interior.ExitAllowance

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Lines

open Variables (Scales)
open Interior (exitError)

/-- At most a power of log(2K), for K ≥ 1. -/
def LogBound (f : ℕ → ℝ) : Prop :=
  ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → f K ≤ C*(1+Real.log (2*K))^m

theorem log_one {K : ℕ} (hK : 1 ≤ K) : 1 ≤ 1+Real.log (2*K) := by
  have : (1:ℝ) ≤ K := by exact_mod_cast hK
  linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*K by linarith)]

namespace LogBound

variable {f g : ℕ → ℝ}

theorem const (c : ℝ) : LogBound fun _ => c :=
  ⟨0,|c|,abs_nonneg c,fun K _ => by simpa using le_abs_self c⟩

theorem mono (h : LogBound g) (hf : ∀ K, 1 ≤ K → f K ≤ g K) : LogBound f := by
  obtain ⟨m,C,hC,hg⟩ := h
  exact ⟨m,C,hC,fun K hK => (hf K hK).trans (hg K hK)⟩

theorem add (hf : LogBound f) (hg : LogBound g) : LogBound fun K => f K+g K := by
  obtain ⟨m,C,hC,hf⟩ := hf
  obtain ⟨n,D,hD,hg⟩ := hg
  refine ⟨max m n,C+D,by positivity,fun K hK => ?_⟩
  have h := log_one hK
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left m n)) hC
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_right m n)) hD
  have h₃ := hf K hK
  have h₄ := hg K hK
  linarith

theorem mul (hf : LogBound f) (hg : LogBound g) (h₀ : ∀ K, 0 ≤ g K) :
    LogBound fun K => f K*g K := by
  obtain ⟨m,C,hC,hf⟩ := hf
  obtain ⟨n,D,hD,hg⟩ := hg
  refine ⟨m+n,C*D,by positivity,fun K hK => ?_⟩
  have h := zero_le_one.trans (log_one hK)
  calc f K*g K ≤ C*(1+Real.log (2*K))^m*(D*(1+Real.log (2*K))^n) :=
        mul_le_mul (hf K hK) (hg K hK) (h₀ K) (by positivity)
    _ = _ := by ring

theorem pow (hf : LogBound f) (h₀ : ∀ K, 0 ≤ f K) (n : ℕ) : LogBound fun K => f K^n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf h₀

/-- Powers of K have bounded logarithms. -/
theorem log_pow {c : ℝ} (hc : 0 ≤ c) (p : ℕ) : LogBound fun K => Real.log (2+c*(K:ℝ)^p) := by
  refine ⟨1,Real.log (2+c)+p,by have := Real.log_nonneg (show 1 ≤ 2+c by linarith); positivity,
    fun K hK => ?_⟩
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hk₀ : (0:ℝ) < K := zero_lt_one.trans_le hk
  have hp : 1 ≤ (K:ℝ)^p := one_le_pow₀ hk
  have h₁ : 2+c*(K:ℝ)^p ≤ (2+c)*(K:ℝ)^p := by linarith
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h₂
  have h₃ : Real.log K ≤ Real.log (2*K) := Real.log_le_log hk₀ (by linarith)
  have h₄ := Real.log_nonneg hk
  have h₅ := Real.log_nonneg (show 1 ≤ 2+c by linarith)
  have h₆ := mul_nonneg h₅ (h₄.trans h₃)
  have h₇ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) p)
  have h₈ := Nat.cast_nonneg (α := ℝ) p
  rw [pow_one]
  linarith

end LogBound

variable {S : Scales} {v : ℝ → ℝ}

theorem error_log (hS : S.Physical v) {D u : ℕ → ℝ} {C : ℝ} (k : ℕ)
    (hD : ∀ K, 0 ≤ D K) (hu : ∀ K, 0 ≤ u K) (hu' : LogBound u)
    (hD' : LogBound fun K => Real.log (2+D K)) :
    LogBound fun K => exitError S (D K) C (u K) k := by
  have ht := hS.t₀_ge
  have ha := hS.a_pos
  have h₀ := Real.log_nonneg (show 1 ≤ 2+S.t₀ by linarith)
  have h := ((hu'.add (LogBound.const (Real.log (2+S.t₀)))).add hD').add
    (LogBound.const ((k:ℝ)/S.a))
  have hp := h.pow (fun K => by
    have := hu K
    have := Real.log_nonneg (show 1 ≤ 2+D K by linarith [hD K])
    positivity) k
  exact ((LogBound.const C).mul hp (fun K => by
    have := hu K
    have := Real.log_nonneg (show 1 ≤ 2+D K by linarith [hD K])
    positivity)).mul (LogBound.const S.R) fun _ => hS.R_pos.le

/-- All numbers of the panel step. A₀ is the exponent in the probability of a return, D the
size of the boxes and D' that of the tube, u the parameter of the old estimates, and L the
cost of the pieces of a step, which depends on u. -/
theorem numbers (hS : S.Physical v) {D C A₀ : ℝ} {L D' u : ℕ → ℝ} {k : ℕ} (hD : 0 < D)
    (hC : 1 ≤ C) (hL : ∀ K, 0 < L K) (hL' : LogBound L)
    (hA₀ : 0 ≤ A₀) (hD₀ : ∀ K, 0 < D' K) (hu : ∀ K, 1 ≤ u K)
    (hu' : LogBound u) (hD' : LogBound fun K => Real.log (2+D' K)) :
    ∃ A H₁ H₂ u₁ u₂ R₁ R₂ : ℕ → ℝ, LogBound A ∧ LogBound R₁ ∧ LogBound R₂ ∧
      LogBound u₁ ∧ LogBound u₂ ∧ LogBound H₁ ∧ LogBound H₂ ∧ ∀ K,
        1 ≤ H₁ K ∧ u K+A₀*H₁ K^2 ≤ u₁ K ∧ u K+A₀*H₂ K^2 ≤ u₂ K ∧ 1 ≤ u₁ K ∧ 1 ≤ u₂ K ∧
        exitError S (D' K) C (u K) k+3 ≤ A K ∧ exitError S D C (u₁ K) k+3 ≤ R₁ K ∧
        exitError S D C (u₂ K) k+3 ≤ R₂ K ∧ 20*R₁ K ≤ R₂ K ∧ 2*A K+L K ≤ H₁ K ∧
        H₁ K ≤ H₂ K ∧ 10*R₁ K+L K ≤ H₂ K ∧ L K+4*A K ≤ R₁ K ∧ 0 ≤ A K ∧ 1 ≤ R₁ K := by
  have hc := LogBound.const
  have pos {D u : ℝ} (h₁ : 0 < D) (h₂ : 1 ≤ u) : 0 < exitError S D C u k :=
    Interior.exit_error_pos hS h₁ h₂ hC
  have hDl : LogBound fun _ => Real.log (2+D) := hc _
  -- the old error
  let A : ℕ → ℝ := fun K => exitError S (D' K) C (u K) k+3
  have hA : LogBound A := (error_log hS k (fun K => (hD₀ K).le)
    (fun K => zero_le_one.trans (hu K)) hu' hD').add (hc 3)
  have A₁ K : 3 ≤ A K := by have := pos (hD₀ K) (hu K); change 3 ≤ _+3; linarith
  -- level one
  let H₁ : ℕ → ℝ := fun K => 2*A K+L K
  have hH₁ : LogBound H₁ := ((hc 2).mul hA (fun K => by linarith [A₁ K,hL K])).add hL'
  have H₁₀ K : 1 ≤ H₁ K := by change 1 ≤ 2*A K+L K; linarith [A₁ K,hL K]
  let u₁ : ℕ → ℝ := fun K => u K+A₀*H₁ K^2
  have hu₁ : LogBound u₁ := hu'.add ((hc A₀).mul
    (hH₁.pow (fun K => by linarith [H₁₀ K]) 2) (fun K => by positivity))
  have U₁ K : 1 ≤ u₁ K := le_add_of_le_of_nonneg (hu K) (by positivity)
  let R₁ : ℕ → ℝ := fun K => exitError S D C (u₁ K) k+3+(L K+4*A K)
  have hR₁ : LogBound R₁ := ((error_log hS k (fun _ => hD.le)
    (fun K => zero_le_one.trans (U₁ K)) hu₁ hDl).add (hc 3)).add
      (hL'.add ((hc 4).mul hA (fun K => by linarith [A₁ K,hL K])))
  have E₁ K := pos hD (U₁ K)
  have R₁₀ K : 1 ≤ R₁ K := by
    change 1 ≤ exitError S D C (u₁ K) k+3+(L K+4*A K); linarith [E₁ K,A₁ K,hL K]
  -- level two
  let H₂ : ℕ → ℝ := fun K => H₁ K+(10*R₁ K+L K)
  have hH₂ : LogBound H₂ := hH₁.add (((hc 10).mul hR₁ (fun K => by linarith [R₁₀ K])).add hL')
  have H₂₀ K : 0 ≤ H₂ K := by
    change 0 ≤ H₁ K+(10*R₁ K+L K); linarith [H₁₀ K,R₁₀ K,hL K]
  let u₂ : ℕ → ℝ := fun K => u K+A₀*H₂ K^2
  have hu₂ : LogBound u₂ := hu'.add ((hc A₀).mul (hH₂.pow H₂₀ 2) (fun K => by positivity))
  have U₂ K : 1 ≤ u₂ K := le_add_of_le_of_nonneg (hu K) (by positivity)
  let R₂ : ℕ → ℝ := fun K => exitError S D C (u₂ K) k+3+20*R₁ K
  have hR₂ : LogBound R₂ := ((error_log hS k (fun _ => hD.le)
    (fun K => zero_le_one.trans (U₂ K)) hu₂ hDl).add (hc 3)).add
      ((hc 20).mul hR₁ (fun K => by linarith [R₁₀ K]))
  refine ⟨A,H₁,H₂,u₁,u₂,R₁,R₂,hA,hR₁,hR₂,hu₁,hu₂,hH₁,hH₂,fun K => ⟨H₁₀ K,le_rfl,le_rfl,U₁ K,
    U₂ K,le_rfl,?_,?_,?_,le_rfl,?_,?_,?_,by linarith [A₁ K,hL K],R₁₀ K⟩⟩
  · change _ ≤ exitError S D C (u₁ K) k+3+(L K+4*A K); linarith [A₁ K,hL K]
  · change _ ≤ exitError S D C (u₂ K) k+3+20*R₁ K; linarith [R₁₀ K]
  · change _ ≤ exitError S D C (u₂ K) k+3+20*R₁ K; linarith [pos hD (U₂ K)]
  · change _ ≤ H₁ K+(10*R₁ K+L K); linarith [R₁₀ K,hL K]
  · change _ ≤ H₁ K+(10*R₁ K+L K); linarith [H₁₀ K]
  · change _ ≤ exitError S D C (u₁ K) k+3+(L K+4*A K); linarith [E₁ K]

end TetrominoDeposition.Shells.Lines
