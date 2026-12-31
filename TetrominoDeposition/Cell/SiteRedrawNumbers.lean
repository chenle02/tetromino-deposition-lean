/-
Le Chen. Site redraw proof, the numbers: the chances at a level against its scale, and the
polynomial budget for the slots, the displacement and the sites near a box. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RedrawNumbers
public import TetrominoDeposition.Cell.FixedRecoveryTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

namespace Competition

variable {om : ℝ}

/-- The chances recorded at the level J+1, with the tests of the displacement. -/
theorem site_level_chance (hom : 0 < om) (hom1 : om < 1) {K Cr cr : ℝ} (hK : 1 ≤ K)
    (hCr : 0 < Cr) (hcr : 0 < cr) :
    ∃ C₃ c₃ : ℝ, 0 < C₃ ∧ 0 < c₃ ∧ ∀ (ζ : ℤ) (l J : ℕ),
      5 * ((J+2 : ℕ) : ℝ) *
          ((sitesIn ζ (lvRad (K * 2^l) J)).card * Real.exp (-lvRad (K * 2^l) J)) +
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
          Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om))) ≤
      C₃ * Real.exp (-(c₃ * lvX om (l + 9*(J+1)))) := by
  obtain ⟨C₃,c₃,hC₃,hc₃,hc₃',hlev⟩ := level_chance hom hom1 hK hCr hcr
  refine ⟨240 + C₃,c₃,by linarith,hc₃,fun ζ l J => ?_⟩
  have hρ₀ : 1 ≤ K * 2^l := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ one_le_two)
  have h₂ := hlev ζ l J
  have h₁ : (0:ℝ) ≤ 3 * ((sitesIn ζ (lvRad (K * 2^l) J)).card * Real.exp (-lvRad (K * 2^l) J)) := by
    positivity
  have hX : lvX om (l + 9*(J+1)) ≤ 512 * lvRad (K * 2^l) J := by
    have g₁ := lvX_le_pow hom (l + 9*(J+1))
    have g₂ : (2:ℝ)^(l + 9*(J+1)) = 512 * 2^(l + 9*J) := by
      rw [show l + 9*(J+1) = 9 + (l + 9*J) by ring, pow_add]
      norm_num
    have g₃ : (2:ℝ)^(l + 9*J) ≤ K * 2^(l + 9*J) := le_mul_of_one_le_left (by positivity) hK
    rw [lvRad_pow]
    linarith
  have hJ : ((J+2 : ℕ) : ℝ) ≤ 2 * lvRad (K * 2^l) J := by
    have g₁ : ((J+1 : ℕ) : ℝ) ≤ 512^J := by exact_mod_cast Nat.lt_pow_self (n := J) (by norm_num : 1 < 512)
    have g₂ : (512:ℝ)^J ≤ lvRad (K * 2^l) J := le_mul_of_one_le_right (by positivity) hρ₀
    have g₃ := lvRad_one hρ₀ J
    push_cast at g₁ ⊢
    linarith
  have hρ := lvRad_one hρ₀ J
  have hc := card_sitesIn ζ (show 0 ≤ lvRad (K * 2^l) J by linarith)
  generalize lvRad (K * 2^l) J = ρ at *
  have hx : 0 ≤ lvX om (l + 9*(J+1)) := by have := lvX_one hom1 (l + 9*(J+1)); linarith
  have half := SpatialTest.pow_le_exp_half one_pos (show 0 ≤ ρ by linarith) 2
  have t₁ : 5 * ((J+2 : ℕ) : ℝ) * ((sitesIn ζ ρ).card * Real.exp (-ρ)) ≤
      240 * Real.exp (-(c₃ * lvX om (l + 9*(J+1)))) := by
    have e₁ : Real.exp (-(ρ/2)) ≤ Real.exp (-(c₃ * lvX om (l + 9*(J+1)))) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hc₃' hx
      linarith
    have e₂ : ((2 : ℕ).factorial : ℝ) * (2/1)^2 = 8 := by norm_num [Nat.factorial]
    rw [e₂, one_mul] at half
    have e₃ : ((J+2 : ℕ) : ℝ) * (sitesIn ζ ρ).card ≤ (2*ρ) * (3*ρ) :=
      mul_le_mul hJ (by linarith) (Nat.cast_nonneg _) (by linarith)
    calc 5 * ((J+2 : ℕ) : ℝ) * ((sitesIn ζ ρ).card * Real.exp (-ρ))
        = 5 * (((J+2 : ℕ) : ℝ) * (sitesIn ζ ρ).card) * Real.exp (-ρ) := by ring
      _ ≤ 5 * ((2*ρ) * (3*ρ)) * Real.exp (-ρ) := by gcongr
      _ = 30 * (ρ^2 * Real.exp (-ρ)) := by ring
      _ ≤ 30 * (8 * Real.exp (-(ρ/2))) := mul_le_mul_of_nonneg_left half (by norm_num)
      _ ≤ 240 * Real.exp (-(c₃ * lvX om (l + 9*(J+1)))) := by linarith
  rw [add_mul]
  linarith

/-- A level whose radius reaches H and is not much larger. -/
lemma reach_level {ρ₀ H : ℝ} (hρ : 1 ≤ ρ₀) (hH : 0 ≤ H) :
    ∃ m : ℕ, H ≤ lvRad ρ₀ m ∧ lvRad ρ₀ m ≤ ρ₀ + 512 * H := by
  have ex : ∃ m : ℕ, H ≤ lvRad ρ₀ m := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt H (show (1:ℝ) < 512 by norm_num)
    exact ⟨m,hm.le.trans (le_mul_of_one_le_right (by positivity) hρ)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with e | e
  · rw [e]
    have : lvRad ρ₀ 0 = ρ₀ := by simp [lvRad]
    linarith
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    have g := Nat.find_min ex (show k < Nat.find ex by omega)
    rw [hk, Nat.succ_eq_add_one, lvRad_succ]
    linarith [not_le.1 g]

lemma le_budget {A C e x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hC : 0 ≤ C) (hCA : C ≤ A) (he : e ≤ A)
    (hn : (n:ℝ) ≤ C * (1+x)^e) : n ≤ FixedCount.budget A x := by
  have h₁ : (1+x)^e ≤ (1+x)^A := Real.rpow_le_rpow_of_exponent_le (by linarith) he
  have h₂ : C * (1+x)^e ≤ A * (1+x)^A :=
    mul_le_mul hCA h₁ (Real.rpow_nonneg (by linarith) _) (hC.trans hCA)
  exact_mod_cast (hn.trans h₂).trans (Nat.le_ceil _)

/-- The slots of a level. -/
lemma slots_budget {K A : ℝ} (hK : 1 ≤ K) (h₁ : 2*K ≤ A) (h₂ : K + 1 ≤ A) (l : ℕ) :
    lvCount K l ≤ FixedCount.budget A ((2:ℝ)^l) := by
  have hu : (0:ℝ) < 1 + 2^l := by positivity
  have hu1 : (1:ℝ) ≤ 1 + 2^l := by linarith [pow_pos (two_pos (α := ℝ)) l]
  refine le_budget (C := 2*K) (e := K+1) (by positivity) (by linarith) h₁ h₂ ?_
  have big : (1:ℝ) ≤ K * (1 + 2^l)^K :=
    one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hu1 (by linarith))
  have term : ∀ k ∈ Finset.range (l+1),
      ((⌈K * (1 + (2:ℝ)^k)^K⌉₊ : ℕ) : ℝ) ≤ 2 * (K * (1 + 2^l)^K) := by
    intro k hk
    have g₁ : (2:ℝ)^k ≤ 2^l :=
      pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have g₂ : (1 + (2:ℝ)^k)^K ≤ (1 + 2^l)^K :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have g₃ := (Nat.ceil_lt_add_one (show 0 ≤ K * (1 + (2:ℝ)^k)^K by positivity)).le
    have g₄ := mul_le_mul_of_nonneg_left g₂ (show 0 ≤ K by linarith)
    linarith
  have hl : ((l+1 : ℕ) : ℝ) ≤ 1 + 2^l := by
    have : ((l+1 : ℕ) : ℝ) ≤ 2^l := by exact_mod_cast Nat.lt_pow_self (n := l) one_lt_two
    linarith
  unfold lvCount
  push_cast
  calc ∑ k ∈ Finset.range (l+1), ((⌈K * (1 + (2:ℝ)^k)^K⌉₊ : ℕ) : ℝ)
      ≤ ∑ _k ∈ Finset.range (l+1), 2 * (K * (1 + 2^l)^K) := Finset.sum_le_sum term
    _ = ((l+1 : ℕ) : ℝ) * (2 * (K * (1 + 2^l)^K)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + 2^l) * (2 * (K * (1 + 2^l)^K)) :=
        mul_le_mul_of_nonneg_right hl (by linarith)
    _ = 2*K * (1 + 2^l)^(K+1) := by rw [Real.rpow_add_one hu.ne']; ring

/-- The displacement and the sites near a box, at an entry of level l₀ and its J-th
redraw. The displacement is tested up to a time difference h^Q. -/
lemma near_budget {K D Q A h : ℝ} (hK : 1 ≤ K) (hD : 1 ≤ D) (hQ : 1 ≤ Q) (hh : 1 ≤ h)
    (hA : 450 * K * (K + 512 * D^Q) ≤ A) (hA' : Q + 1 ≤ A) (ζ : ℤ) {l₀ J m : ℕ}
    (hl : h ≤ D * 2^(l₀ + 9*J)) (hm : lvRad (K * 2^l₀) m ≤ K * 2^l₀ + 512 * h^Q) :
    2 * (lvDepth (K * 2^l₀) (max J m) + 1) ≤ FixedCount.budget A ((2:ℝ)^(l₀ + 9*J)) ∧
      (sitesIn ζ (lvRad (K * 2^l₀) J)).card * (2 * (lvDepth (K * 2^l₀) (max J m) + 1)) ≤
        FixedCount.budget A ((2:ℝ)^(l₀ + 9*J)) := by
  have hρ₀ : 1 ≤ K * 2^l₀ := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ one_le_two)
  have hx : (1:ℝ) ≤ 2^(l₀ + 9*J) := one_le_pow₀ one_le_two
  have hx₀ : (2:ℝ)^l₀ ≤ 2^(l₀ + 9*J) := pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
  have hJ := lvRad_pow K l₀ J
  have hd := lvDepth_le hρ₀ (max J m)
  have hc := card_sitesIn ζ (show 0 ≤ lvRad (K * 2^l₀) J by have := lvRad_one hρ₀ J; linarith)
  have hR1 := lvRad_one hρ₀ (max J m)
  have hR : lvRad (K * 2^l₀) (max J m) ≤ K * 2^(l₀ + 9*J) + 512 * h^Q := by
    have g₀ : 0 ≤ h^Q := Real.rpow_nonneg (by linarith) _
    have g₁ := mul_le_mul_of_nonneg_left hx₀ (show 0 ≤ K by linarith)
    rcases max_choice J m with e | e
    · rw [e, hJ]; linarith
    · rw [e]; linarith
  rw [hJ] at hc ⊢
  generalize (2:ℝ)^(l₀ + 9*J) = x at *
  have hu : (0:ℝ) < 1 + x := by linarith
  have hDQ : 1 ≤ D^Q := Real.one_le_rpow hD (by linarith)
  have hV : x ≤ (1+x)^Q := by
    have := Real.self_le_rpow_of_one_le (show 1 ≤ 1 + x by linarith) hQ
    linarith
  have hhQ : h^Q ≤ D^Q * (1+x)^Q := by
    rw [← Real.mul_rpow (by linarith) hu.le]
    refine Real.rpow_le_rpow (by linarith) (hl.trans ?_) (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hR' : lvRad (K * 2^l₀) (max J m) ≤ (K + 512 * D^Q) * (1+x)^Q := by
    have := mul_le_mul_of_nonneg_left hV (show 0 ≤ K by linarith)
    calc _ ≤ K * x + 512 * h^Q := hR
      _ ≤ K * (1+x)^Q + 512 * (D^Q * (1+x)^Q) := by linarith
      _ = _ := by ring
  have hC : 0 ≤ 450 * K * (K + 512 * D^Q) := by positivity
  have hW : 0 ≤ (K + 512 * D^Q) * (1+x)^Q := by positivity
  have dep : ((2 * (lvDepth (K * 2^l₀) (max J m) + 1) : ℕ) : ℝ) ≤
      150 * ((K + 512 * D^Q) * (1+x)^Q) := by
    push_cast
    linarith
  have hKu : 1 ≤ K * (1+x) := one_le_mul_of_one_le_of_one_le hK (by linarith)
  have eC : 450 * K * (K + 512 * D^Q) * (1+x)^(Q+1) =
      (3 * (K * (1+x))) * (150 * ((K + 512 * D^Q) * (1+x)^Q)) := by
    rw [Real.rpow_add_one hu.ne']; ring
  constructor
  · refine le_budget (by linarith) hC hA hA' (dep.trans ?_)
    rw [eC]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  · refine le_budget (by linarith) hC hA hA' ?_
    rw [eC, Nat.cast_mul]
    refine mul_le_mul (hc.trans ?_) dep (Nat.cast_nonneg _) (by linarith)
    have : K * (1+x) = K + K*x := by ring
    linarith

end Competition

end TetrominoDeposition.Cell
