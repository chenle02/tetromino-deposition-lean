/-
Le Chen. The dyadic duration at which a small velocity is paid for. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Dual.Estimates
public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Tilted

open Variables (Scales)
open TetrominoDeposition.Shells.Dual

variable {S : Scales} {v : ℝ → ℝ}

/-- The dual cost at a fixed multiple of u_r is at most a multiple of b(r)/r. -/
lemma phi_multiple (h : Standing S v) (k : ℕ) :
    ∃ C T : ℝ, 0 < C ∧ S.t₀ ≤ T ∧ ∀ r, T ≤ r →
      BddAbove (values v (3^k*S.u r)) ∧ phi v (3^k*S.u r)*r ≤ C*S.B r := by
  have hA := h.one_le_A
  have hA₀ : 0 < Standing.A S := zero_lt_one.trans_le hA
  have hk : 0 < Standing.A S^k := pow_pos hA₀ k
  have hm := h.one_le_m₀
  have ht := h.t₀_pos
  have hbase : S.t₀ ≤ S.t₀*Standing.m₀ S := le_mul_of_one_le_right ht.le hm
  refine ⟨Standing.K S*Standing.A S^k,Standing.A S^k*(S.t₀*Standing.m₀ S),
    mul_pos h.K_pos hk,hbase.trans (le_mul_of_one_le_left (ht.le.trans hbase) (one_le_pow₀ hA)),?_⟩
  intro r hr
  have hr₁ : S.t₀*Standing.m₀ S ≤ r/Standing.A S^k := (le_div_iff₀' hk).mpr hr
  have hu : ∀ j ≤ k, 3^j*S.u r ≤ S.u (r/Standing.A S^j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hs : S.t₀ ≤ r/Standing.A S^j/Standing.A S := by
        rw [div_div,← pow_succ]
        refine hbase.trans (hr₁.trans ?_)
        exact div_le_div_of_nonneg_left
          ((mul_pos hk (ht.trans_le hbase)).le.trans hr) (pow_pos hA₀ _) (pow_le_pow_right₀ hA hj)
      have h₁ := h.u_triple hs
      rw [div_div,← pow_succ] at h₁
      calc 3^(j+1)*S.u r = 3*(3^j*S.u r) := by ring
        _ ≤ 3*S.u (r/Standing.A S^j) := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ ≤ _ := h₁
  have hr₂ : 0 < r/Standing.A S^k := (ht.trans_le hbase).trans_le hr₁
  have hr₀ : 0 < r := (div_pos_iff_of_pos_right hk).mp hr₂
  obtain ⟨hb,-,hc,-⟩ := h.comparison_at hr₁
  obtain ⟨hb',hc'⟩ := h.phi_mono (mul_nonneg (by positivity) (h.u_pos hr₀).le) (hu k le_rfl) hb
  refine ⟨hb',(mul_le_mul_of_nonneg_right (hc'.trans hc) hr₀.le).trans ?_⟩
  have hB : S.B (r/Standing.A S^k) ≤ S.B r := h.B_mono hr₂ (div_le_self hr₀.le (one_le_pow₀ hA))
  have he : Standing.K S*S.B (r/Standing.A S^k)/(r/Standing.A S^k)*r =
      Standing.K S*Standing.A S^k*S.B (r/Standing.A S^k) := by
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left hB (mul_pos h.K_pos hk).le

/-- A small velocity q is either of order u_t, or lies between two multiples
of u_r for some r = t/2^j above the threshold. -/
lemma dual_choice (h : Standing S v) (t₁ K : ℝ) :
    ∃ q₀ C T : ℝ, 0 < q₀ ∧ 0 < C ∧ S.t₀ ≤ T ∧ t₁ ≤ T ∧ ∀ t, T ≤ t → ∀ q, 0 ≤ q → q ≤ q₀ →
      ∃ j : ℕ, T ≤ t/2^j ∧ BddAbove (values v q) ∧ phi v q*(t/2^j) ≤ C*S.B (t/2^j) ∧
        (j = 0 ∨ K*S.u (t/2^j) ≤ q) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*K) (by norm_num : (1:ℝ) < 3)
  obtain ⟨C,T',hC,hT',hφ⟩ := phi_multiple h k
  let T := max T' t₁
  have hT : S.t₀ ≤ T := hT'.trans (le_max_left _ _)
  have hT₀ : 0 < T := h.t₀_pos.trans_le hT
  refine ⟨3^k*S.u (2*T),C,T,mul_pos (by positivity) (h.u_pos (by positivity)),hC,hT,
    le_max_right _ _,?_⟩
  intro t ht q hq hq₀
  have hex : ∃ j : ℕ, T ≤ t/2^j ∧ q ≤ 3^k*S.u (t/2^j) := by
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hT₀).mpr ht) (by norm_num : (1:ℝ) < 2)
    have h2 : (0:ℝ) < 2^n := by positivity
    have h₁ : T ≤ t/2^n := (le_div_iff₀' h2).mpr ((le_div_iff₀ hT₀).mp hn)
    refine ⟨n,h₁,hq₀.trans (mul_le_mul_of_nonneg_left (h.u_anti (hT.trans h₁) ?_)
      (by positivity))⟩
    rw [div_le_iff₀ h2]
    have := (div_lt_iff₀ hT₀).mp hn'
    rw [pow_succ] at this
    linarith
  classical
  let j := Nat.find hex
  obtain ⟨h₁,h₂⟩ : T ≤ t/2^j ∧ q ≤ 3^k*S.u (t/2^j) := Nat.find_spec hex
  obtain ⟨hb,hc⟩ := hφ _ ((le_max_left _ _).trans h₁)
  obtain ⟨hb',hc'⟩ := h.phi_mono hq h₂ hb
  have hr₀ : 0 < t/2^j := hT₀.trans_le h₁
  refine ⟨j,h₁,hb',(mul_le_mul_of_nonneg_right hc' hr₀.le).trans hc,?_⟩
  rcases Nat.eq_zero_or_eq_succ_pred j with hj|hj
  · exact .inl hj
  right
  have hmin := Nat.find_min hex (Nat.pred_lt_self (show 0 < j by omega))
  have he : t/2^(j.pred) = 2*(t/2^j) := by
    conv_rhs => rw [hj,Nat.succ_eq_add_one,pow_succ]
    field_simp
  change ¬(T ≤ t/2^(j.pred) ∧ q ≤ 3^k*S.u (t/2^(j.pred))) at hmin
  rw [he] at hmin
  have h₃ : 3^k*S.u (2*(t/2^j)) < q := by
    by_contra hn
    exact hmin ⟨by linarith,le_of_not_gt hn⟩
  have h₄ : S.u (t/2^j) ≤ 2*S.u (2*(t/2^j)) := by
    have hW := h.physical.W_mono hr₀ (by linarith : t/2^j ≤ 2*(t/2^j))
    rw [Standing.W_eq_mul hr₀,Standing.W_eq_mul (by positivity : 0 < 2*(t/2^j))] at hW
    refine le_of_mul_le_mul_left ?_ hr₀
    linarith
  have h₅ := h.u_pos (by positivity : 0 < 2*(t/2^j))
  have h₆ := h.u_pos hr₀
  rcases le_total K 0 with hK|hK
  · exact (mul_nonpos_of_nonpos_of_nonneg hK h₆.le).trans hq
  calc K*S.u (t/2^j) ≤ K*(2*S.u (2*(t/2^j))) := mul_le_mul_of_nonneg_left h₄ hK
    _ = 2*K*S.u (2*(t/2^j)) := by ring
    _ ≤ 3^k*S.u (2*(t/2^j)) := mul_le_mul_of_nonneg_right hk.le h₅.le
    _ ≤ q := h₃.le

end TetrominoDeposition.Shells.Tilted
