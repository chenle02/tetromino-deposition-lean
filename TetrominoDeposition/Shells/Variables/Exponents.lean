/-
Le Chen. Choose the contraction before the tolerance, and the reserve before the readers.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Accuracy
public import TetrominoDeposition.Ordered.Absorb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

lemma large_J (s : S.Physical V) (B₀ : ℝ) :
    ∃ J : ℝ, 2 ≤ J ∧ B₀ * (S.R * J^S.b)^2 ≤ J/4 := by
  have h : S.b * ((2 : ℕ) : ℝ) < 1 := by push_cast; linarith [s.b_lt]
  obtain ⟨J,hJ,h₁⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (Ordered.absorb_power (4*B₀*S.R^2) h)).exists
  rw [Real.rpow_one, Real.rpow_mul_natCast (by linarith : 0 ≤ J)] at h₁
  exact ⟨J,hJ,by linarith only [h₁]⟩

lemma small_eps (hj : 2 ≤ J) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/4 ∧ 20*J*ε ≤ 1 := by
  have h : 0 < 20*J := by linarith
  exact ⟨1/(20*J),one_div_pos.mpr h,(div_lt_iff₀ h).mpr (by linarith),
    (mul_div_cancel₀ _ h.ne').le⟩

lemma small_sigma (s : S.Physical V) (hj : 2 ≤ J) (k : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ*k < S.a ∧
      2*σ*((6:ℕ):ℝ) + S.b*((2:ℕ):ℝ) < 1 ∧ (J^σ)^4 ≤ 2 := by
  have hc : ContinuousAt (fun σ : ℝ => (J^σ)^4) 0 :=
    (Real.continuousAt_const_rpow (by linarith : J ≠ 0)).pow 4
  have h₁ : ∀ᶠ σ : ℝ in nhds 0, (J^σ)^4 < 2 :=
    hc.eventually (eventually_lt_nhds (by norm_num))
  have h₂ : ∀ᶠ σ : ℝ in nhds 0, σ*k < S.a :=
    (continuousAt_id.mul continuousAt_const).eventually
      (eventually_lt_nhds (by simpa using s.a_pos))
  have h₃ : ContinuousAt
      (fun σ : ℝ => 2*σ*((6:ℕ):ℝ) + S.b*((2:ℕ):ℝ)) 0 := by fun_prop
  have h₄ := h₃.eventually (eventually_lt_nhds (b:=(1:ℝ)) (by norm_num;linarith [s.b_lt]))
  have h₅ := (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).and (h₂.and (h₄.and h₁))
  obtain ⟨σ,hσ,h₆,h₇,h₈,h₉⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ x in nhdsWithin (0:ℝ) (Ioi 0), x ∈ Ioi (0:ℝ)).and (h₅.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨σ,hσ,h₆.le,h₇,h₈,h₉.le⟩

lemma large_N (s : S.Physical V) (hd : 0 < d) (hσ : 0 < σ) (k : ℕ) (P : ℝ) :
    ∃ N : ℕ, 3 ≤ N ∧ k+2 ≤ N ∧ 1 ≤ decayPower S * ((N+1:ℕ):ℝ) ∧
      1 ≤ σ*((N-3:ℕ):ℝ) ∧ P ≤ d*(2*σ*(N:ℝ)) := by
  have h₀ := s.decay_pos
  have h := mul_pos hd (by positivity : 0 < 2*σ)
  obtain ⟨m₁,h₁⟩ := exists_nat_ge (1/decayPower S)
  obtain ⟨m₂,h₂⟩ := exists_nat_ge (1/σ)
  obtain ⟨m₃,h₃⟩ := exists_nat_ge (P/(d*(2*σ)))
  let N := k+m₁+m₂+m₃+3
  have hi : m₁ ≤ N+1 := by unfold N;omega
  have hj : m₂ ≤ N-3 := by unfold N;omega
  have hk : m₃ ≤ N := by unfold N;omega
  refine ⟨N,by unfold N;omega,by unfold N;omega,?_,?_,?_⟩
  · exact (div_le_iff₀' h₀).mp (h₁.trans (Nat.cast_le.mpr hi))
  · exact (div_le_iff₀' hσ).mp (h₂.trans (Nat.cast_le.mpr hj))
  · rw [← mul_assoc]
    exact (div_le_iff₀' h).mp (h₃.trans (Nat.cast_le.mpr hk))

lemma small_rho (m N : ℕ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → slow m N ρ := by
  let b : ℝ := ((m*N+m*N:ℕ):ℝ)
  have hb : 0 < b+1 := by unfold b;positivity
  exact ⟨1/(b+1),one_div_pos.mpr hb,fun ρ h h' =>
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h.le).trans
      ((le_div_iff₀' hb).mp h')⟩

end TetrominoDeposition.Shells.Variables
