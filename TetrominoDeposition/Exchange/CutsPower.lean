/-
Le Chen. Count moments. The number of dyadic scales, the failures of the tests and the
size of the weights. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsOrigin
public import TetrominoDeposition.Exchange.CutsScales

@[expose] public section
noncomputable section

open Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange.Moments

open Shells
open Shells.Variables (Scales indices radius)

lemma power_sum {ι : Type*} (I : Finset ι) (x : ι → ℝ≥0∞) {k : ℕ} (hk : 0 < k) :
    (∑ j ∈ I, x j)^k ≤ (I.card:ℝ≥0∞)^k * ∑ j ∈ I, x j^k := by
  rcases I.eq_empty_or_nonempty with rfl | h
  · simp [hk.ne']
  obtain ⟨a,ha,hm⟩ := I.exists_max_image x h
  calc _ ≤ ((I.card:ℝ≥0∞)*x a)^k := by
        refine pow_le_pow_left ?_ k
        simpa using Finset.sum_le_card_nsmul I x (x a) hm
    _ = (I.card:ℝ≥0∞)^k * x a^k := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_right (Finset.single_le_sum (f := fun j => x j^k)
        (fun _ _ => zero_le) ha) _

variable {d e n : ℝ}

/-- At most n^e scales. -/
lemma card_upper (hn : 1 ≤ n) (he : 0 ≤ e) : ((indices d e n).card:ℝ) ≤ n^e := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn
  set m := ⌊e*Real.log n/Real.log 2⌋₊ with hm
  have h1 : (indices d e n).card ≤ m+1 := by
    rw [indices,Nat.card_Ico]
    exact Nat.sub_le _ _
  have h3 : ((m+1:ℕ):ℝ) ≤ 2^m := by exact_mod_cast Nat.lt_two_pow_self
  have h4 : (m:ℝ) ≤ e*Real.log n/Real.log 2 := Nat.floor_le (by positivity)
  rw [le_div_iff₀ h2] at h4
  have h5 : (2:ℝ)^m ≤ n^e := by
    rw [← Real.exp_log (show (0:ℝ) < 2^m by positivity),Real.log_pow,
      Real.rpow_def_of_pos (by linarith),Real.exp_le_exp]
    linarith
  calc ((indices d e n).card:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast h1
    _ ≤ _ := h3.trans h5

/-- At least a multiple of log n scales. -/
lemma card_lower (hn : 1 ≤ n) (hd : 0 ≤ d) :
    (e-d)*(Real.log n/Real.log 2)-1 ≤ ((indices d e n).card:ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn
  rw [indices,Nat.card_Ico]
  have h1 := Nat.lt_floor_add_one (e*Real.log n/Real.log 2)
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ d*Real.log n/Real.log 2 by positivity)
  set a := ⌊e*Real.log n/Real.log 2⌋₊
  set b := ⌈d*Real.log n/Real.log 2⌉₊
  have h4 : ((a+1:ℕ):ℝ) ≤ ((a+1-b:ℕ):ℝ)+b := by
    exact_mod_cast (show a+1 ≤ a+1-b+b by omega)
  push_cast at h4
  have h5 : (e-d)*(Real.log n/Real.log 2) = e*Real.log n/Real.log 2-d*Real.log n/Real.log 2 := by
    ring
  rw [h5]
  linarith

/-- The probability that half of the tests fail, for small failure probability. -/
lemma tests_small (hn : 1 ≤ n) (hd : 0 ≤ d) (hde : d < e) {J : ℝ} (M : ℕ) (hM : J/(e-d) ≤ M) :
    (2:ℝ≥0∞)^(indices d e n).card *
        ENNReal.ofReal ((1/2:ℝ)^(2*(M+1)))^(((indices d e n).card+1)/2) ≤
      ENNReal.ofReal (2^M*n^(-J)) := by
  set q := (indices d e n).card with hq
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn
  have hn0 : 0 < n := by linarith
  have e2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [e2,← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ((1/2:ℝ)^(2*(M+1)))^((q+1)/2) ≤ (1/2:ℝ)^((M+1)*q) := by
    rw [← pow_mul]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    calc (M+1)*q ≤ (M+1)*(2*((q+1)/2)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h3 : (2:ℝ)^q*(1/2:ℝ)^((M+1)*q) = (1/2:ℝ)^(M*q) := by
    rw [show (M+1)*q = q+M*q by ring,pow_add,← mul_assoc,← mul_pow]
    norm_num
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h3.trans_le ?_)
  have h4 : (1/2:ℝ)^(M*q) = Real.exp (-(M*q*Real.log 2)) := by
    rw [← Real.exp_log (show (0:ℝ) < (1/2)^(M*q) by positivity),Real.log_pow,one_div,Real.log_inv]
    congr 1; push_cast; ring
  have h5 : (2:ℝ)^M*n^(-J) = Real.exp (M*Real.log 2-J*Real.log n) := by
    rw [Real.rpow_def_of_pos hn0,← Real.exp_log (show (0:ℝ) < 2^M by positivity),← Real.exp_add,
      Real.log_pow]
    congr 1; ring
  rw [h4,h5,Real.exp_le_exp]
  have h6 := card_lower (e := e) hn hd
  rw [← hq] at h6
  have h7 : J ≤ M*(e-d) := (div_le_iff₀ (by linarith)).mp hM
  have h8 : (e-d)*Real.log n ≤ (q+1)*Real.log 2 := by
    have := mul_le_mul_of_nonneg_right h6 h2.le
    have e3 : (Real.log n/Real.log 2)*Real.log 2 = Real.log n := div_mul_cancel₀ _ h2.ne'
    nlinarith
  have h9 : J*Real.log n ≤ M*((e-d)*Real.log n) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h7 hl
  have h10 : (M:ℝ)*((e-d)*Real.log n) ≤ M*((q+1)*Real.log 2) :=
    mul_le_mul_of_nonneg_left h8 M.cast_nonneg
  linarith

variable {S : Scales} {v : ℝ → ℝ}

/-- The cost scale has a positive power as a lower bound. -/
lemma cost_lower (h : S.Physical v) : ∃ c : ℝ, 0 < c ∧ ∀ x, S.t₀ ≤ x → c*x^S.a ≤ S.B x := by
  have ht : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  have hR : 0 < S.R := one_pos.trans_le h.R_ge
  have hB := h.pos _ ht
  refine ⟨S.B S.t₀/(S.R*S.t₀^S.a),by positivity,fun x hx => ?_⟩
  have h1 := (h.ratios _ _ le_rfl hx).1
  rw [Real.div_rpow (ht.trans_le hx).le ht.le,div_div,div_le_div_iff₀ (by positivity) hB] at h1
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

/-- The width is at most a multiple of the time. -/
lemma width_upper (h : S.Physical v) : ∃ C : ℝ, 0 < C ∧ ∀ x, S.t₀ ≤ x → S.W x ≤ C*x := by
  have ht : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  have hB := h.pos _ ht
  refine ⟨S.B S.t₀^2/S.t₀,by positivity,fun x hx => ?_⟩
  have hx0 := ht.trans_le hx
  have h1 := (h.ratios _ _ le_rfl hx).2.2
  have h2 := pow_le_pow_left₀ (div_nonneg (h.pos _ hx0).le hB.le) h1 2
  rw [Real.sq_sqrt (by positivity),div_pow,div_le_div_iff₀ (by positivity) ht] at h2
  change S.B x^2 ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith

/-- The number of pairs represented by one centre is a small power. -/
lemma weight_upper (h : S.Physical v) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℝ) (j : ℕ), 1 ≤ n → S.t₀ ≤ n^d →
    0 ≤ e → j ∈ indices d e n → 1 ≤ S.W (radius j) →
      ((2^j*⌈S.W (radius j)⌉.toNat:ℕ):ℝ) ≤ C*n^(2*e) := by
  obtain ⟨C,hC,hW⟩ := width_upper h
  refine ⟨2*C,by positivity,fun n j hn ht he hj h1 => ?_⟩
  obtain ⟨r1,r2⟩ := index_radius hn he hj
  have h3 := hW _ (ht.trans r1)
  have h4 : ((⌈S.W (radius j)⌉.toNat:ℕ):ℝ) ≤ 2*S.W (radius j) := by
    have e1 : ((⌈S.W (radius j)⌉.toNat:ℕ):ℤ) = ⌈S.W (radius j)⌉ :=
      Int.toNat_of_nonneg (Int.ceil_nonneg (by linarith))
    have e2 : ((⌈S.W (radius j)⌉.toNat:ℕ):ℝ) = (⌈S.W (radius j)⌉:ℝ) := by exact_mod_cast e1
    rw [e2]
    linarith [Int.ceil_lt_add_one (S.W (radius j))]
  have hr : (0:ℝ) < radius j := by rw [radius]; positivity
  push_cast
  calc (2:ℝ)^j*(⌈S.W (radius j)⌉.toNat:ℝ) ≤ radius j*(2*(C*radius j)) :=
        mul_le_mul_of_nonneg_left (by linarith) hr.le
    _ = 2*C*(radius j*radius j) := by ring
    _ ≤ 2*C*(n^e*n^e) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by linarith)]; ring_nf

end TetrominoDeposition.Exchange.Moments
