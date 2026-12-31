/-
Le Chen. Redraw proof, the numbers: the chances recorded at a level, the loss of allowance,
summability and the absorption of polynomial factors. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RedrawLevels
public import TetrominoDeposition.Cell.BondNumbers

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

/-- 2^(lam (1 - om)), the scale of the exponent at the level lam. -/
def lvX (om : ℝ) (lam : ℕ) : ℝ := (2:ℝ)^((lam:ℝ) * (1-om))

variable {om : ℝ}

lemma lvX_one (hom1 : om < 1) (lam : ℕ) : 1 ≤ lvX om lam :=
  Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg _) (by linarith))

lemma lvX_ge (lam : ℕ) : 1 + (lam:ℝ) * (1-om) * Real.log 2 ≤ lvX om lam := by
  unfold lvX
  rw [Real.rpow_def_of_pos two_pos]
  have := Real.add_one_le_exp (Real.log 2 * ((lam:ℝ) * (1-om)))
  linarith

lemma lvX_le_pow (hom : 0 < om) (lam : ℕ) : lvX om lam ≤ (2:ℝ)^lam := by
  unfold lvX
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  nlinarith [Nat.cast_nonneg (α := ℝ) lam]

/-- lvX at lam + 18 against a power of a number above 2^lam. -/
lemma lvX_shift (hom : 0 < om) (hom1 : om < 1) (lam : ℕ) {y : ℝ} (hy : (2:ℝ)^lam ≤ y) :
    lvX om (lam + 18) ≤ 2^18 * y^(1-om) := by
  have hβ : 0 ≤ 1 - om := by linarith
  have e₁ : lvX om (lam + 18) = (2:ℝ)^((lam:ℝ) * (1-om)) * (2:ℝ)^((18:ℝ) * (1-om)) := by
    unfold lvX
    rw [← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  have e₂ : (2:ℝ)^((lam:ℝ) * (1-om)) = ((2:ℝ)^lam)^(1-om) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have h₁ : (2:ℝ)^((18:ℝ) * (1-om)) ≤ 2^18 := by
    have : (2:ℝ)^((18:ℝ) * (1-om)) ≤ (2:ℝ)^(18:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have e₃ : (2:ℝ)^(18:ℝ) = 2^18 := by
      rw [show (18:ℝ) = ((18:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    linarith
  have h₂ : ((2:ℝ)^lam)^(1-om) ≤ y^(1-om) := Real.rpow_le_rpow (by positivity) hy hβ
  have h₃ : 0 ≤ y^(1-om) := Real.rpow_nonneg ((by positivity : (0:ℝ) ≤ 2^lam).trans hy) _
  rw [e₁, e₂, mul_comm]
  exact mul_le_mul h₁ h₂ (Real.rpow_nonneg (by positivity) _) (by positivity)

lemma mul_exp_le {a y : ℝ} (ha : 0 < a) :
    y * Real.exp (-(a*y)) ≤ (2/a) * Real.exp (-(a*y/2)) := by
  have h₁ := Real.add_one_le_exp (a*y/2)
  have h₂ : y ≤ (2/a) * Real.exp (a*y/2) := by
    have e₀ : y = (2/a) * (a*y/2) := by field_simp
    have h₃ : (2/a) * (a*y/2) ≤ (2/a) * Real.exp (a*y/2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact e₀.le.trans h₃
  have e : Real.exp (a*y/2) * Real.exp (-(a*y)) = Real.exp (-(a*y/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc y * Real.exp (-(a*y)) ≤ (2/a) * Real.exp (a*y/2) * Real.exp (-(a*y)) :=
        mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
    _ = (2/a) * Real.exp (-(a*y/2)) := by rw [mul_assoc, e]

/-- The chances recorded at the level J+1 of an entry at the level l, against
the scale of the level l + 9 (J+1). -/
theorem level_chance (hom : 0 < om) (hom1 : om < 1) {K Cr cr : ℝ} (hK : 1 ≤ K) (hCr : 0 < Cr)
    (hcr : 0 < cr) :
    ∃ C₃ c₃ : ℝ, 0 < C₃ ∧ 0 < c₃ ∧ c₃ ≤ 1/1024 ∧ ∀ (ζ : ℤ) (l J : ℕ),
      3 * ((sitesIn ζ (lvRad (K * 2^l) J)).card * Real.exp (-lvRad (K * 2^l) J)) +
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
          Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om))) ≤
      C₃ * Real.exp (-(c₃ * lvX om (l + 9*(J+1)))) := by
  have ha0 : 0 < cr / 2^18 := by positivity
  have hβ : 0 < 1 - om := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hT : 0 < Cr * (2/(cr / 2^18)) / ((1-om) * Real.log 2) :=
    div_pos (mul_pos hCr (div_pos two_pos ha0)) (mul_pos hβ hlog)
  have hc₃ : 0 < min (1/1024 : ℝ) (cr / 2^18 / 2) := lt_min (by norm_num) (by positivity)
  refine ⟨18 + Cr * (2/(cr / 2^18)) / ((1-om) * Real.log 2),min (1/1024) (cr / 2^18 / 2),
    by linarith,hc₃,min_le_left _ _,fun ζ l J => ?_⟩
  have hX1 := lvX_one hom1 (l + 9*(J+1))
  have hρ₀ : 1 ≤ K * 2^l := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ one_le_two)
  have hρ1 := lvRad_one hρ₀ J
  have hρX : lvX om (l + 9*(J+1)) ≤ 512 * lvRad (K * 2^l) J := by
    have h₁ := lvX_le_pow hom (l + 9*(J+1))
    have h₂ : (2:ℝ)^(l + 9*(J+1)) = 512 * (512^J * 2^l) := by
      rw [show l + 9*(J+1) = 9 + (9*J + l) by ring, pow_add, pow_add, pow_mul]
      norm_num
    have h₃ : (512:ℝ)^J * 2^l ≤ lvRad (K * 2^l) J := by
      unfold lvRad
      gcongr
      exact le_mul_of_one_le_left (by positivity) hK
    linarith
  -- the depth tests
  have t₁ : 3 * ((sitesIn ζ (lvRad (K * 2^l) J)).card * Real.exp (-lvRad (K * 2^l) J)) ≤
      18 * Real.exp (-(min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)))) := by
    have hc := card_sitesIn ζ (show 0 ≤ lvRad (K * 2^l) J by linarith)
    have h₁ : ((sitesIn ζ (lvRad (K * 2^l) J)).card : ℝ) ≤ 3 * lvRad (K * 2^l) J := by linarith
    have h₂ := mul_exp_le (a := 1) (y := lvRad (K * 2^l) J) one_pos
    have h₃ : Real.exp (-(1 * lvRad (K * 2^l) J / 2)) ≤
        Real.exp (-(min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)))) := by
      rw [Real.exp_le_exp]
      have g : min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)) ≤
          1/1024 * lvX om (l + 9*(J+1)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      linarith
    have h₄ : (0:ℝ) < Real.exp (-lvRad (K * 2^l) J) := Real.exp_pos _
    calc 3 * ((sitesIn ζ (lvRad (K * 2^l) J)).card * Real.exp (-lvRad (K * 2^l) J))
        ≤ 3 * (3 * lvRad (K * 2^l) J * Real.exp (-lvRad (K * 2^l) J)) := by gcongr
      _ = 9 * (lvRad (K * 2^l) J * Real.exp (-(1 * lvRad (K * 2^l) J))) := by rw [one_mul]; ring
      _ ≤ 9 * ((2/1) * Real.exp (-(1 * lvRad (K * 2^l) J / 2))) := by gcongr
      _ ≤ 18 * Real.exp (-(min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)))) := by linarith
  -- the range tests
  have t₂ : ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
      Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om))) ≤
      Cr * (2/(cr / 2^18)) / ((1-om) * Real.log 2) *
        Real.exp (-(min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)))) := by
    have each : ∀ j ∈ Finset.range J, ∀ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
        Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om))) ≤
          Cr * Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1)))) := by
      intro j hj e he
      have hjJ := Finset.mem_range.1 hj
      obtain ⟨he₁,-⟩ := Finset.mem_Ico.1 he
      have hy : (2:ℝ)^(l + 9*(J-1)) ≤ (2:ℝ)^e * lvWide (K * 2^l) j := by
        have w₁ := lvWide_ge (K * 2^l) j
        have w₂ : (512:ℝ)^j * 2^l ≤ lvRad (K * 2^l) j := by
          unfold lvRad
          gcongr
          exact le_mul_of_one_le_left (by positivity) hK
        have w₃ : (0:ℝ) ≤ lvDepth (K * 2^l) j := Nat.cast_nonneg _
        have w₄ : (2:ℝ)^(9*(J-1-j)) ≤ 2^e := pow_le_pow_right₀ one_le_two he₁
        calc (2:ℝ)^(l + 9*(J-1)) = 2^(9*(J-1-j)) * (512^j * 2^l) := by
              rw [show (512:ℝ) = 2^9 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
              congr 1
              omega
          _ ≤ (2:ℝ)^e * lvWide (K * 2^l) j :=
              mul_le_mul w₄ (by linarith) (by positivity) (by positivity)
      have sh := lvX_shift hom hom1 (l + 9*(J-1)) hy
      have e₁ : l + 9*(J-1) + 18 = l + 9*(J+1) := by omega
      rw [e₁] at sh
      have g : cr / 2^18 * lvX om (l + 9*(J+1)) ≤
          cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om) := by
        calc cr / 2^18 * lvX om (l + 9*(J+1))
            ≤ cr / 2^18 * (2^18 * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om)) :=
              mul_le_mul_of_nonneg_left sh ha0.le
          _ = cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om) := by field_simp
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hCr.le
    have cardI : ∀ j ∈ Finset.range J, (Finset.Ico (9*(J-1-j)) (9*(J-j))).card = 9 := by
      intro j hj
      have := Finset.mem_range.1 hj
      rw [Nat.card_Ico]
      omega
    have inner : ∀ j ∈ Finset.range J, ∑ _e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
        Cr * Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1)))) =
          9 * (Cr * Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1))))) := by
      intro j hj
      rw [Finset.sum_const, cardI j hj, nsmul_eq_mul]
      norm_num
    have tot : ∑ j ∈ Finset.range J, ∑ _e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
        Cr * Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1)))) =
          ((9*J : ℕ) : ℝ) * (Cr * Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1))))) := by
      rw [Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have hJ : ((9*J : ℕ) : ℝ) ≤ lvX om (l + 9*(J+1)) / ((1-om) * Real.log 2) := by
      have g := lvX_ge (om := om) (l + 9*(J+1))
      have gl : ((9*J : ℕ) : ℝ) ≤ ((l + 9*(J+1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 9*J ≤ l + 9*(J+1))
      rw [le_div_iff₀ (mul_pos hβ hlog)]
      have := mul_le_mul_of_nonneg_right gl (mul_pos hβ hlog).le
      nlinarith
    have m := mul_exp_le (a := cr / 2^18) (y := lvX om (l + 9*(J+1))) ha0
    have h₃ : Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1)) / 2)) ≤
        Real.exp (-(min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)))) := by
      rw [Real.exp_le_exp]
      have g : min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)) ≤
          cr / 2^18 / 2 * lvX om (l + 9*(J+1)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      linarith
    have hCβ : 0 ≤ Cr / ((1-om) * Real.log 2) := (div_pos hCr (mul_pos hβ hlog)).le
    calc ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
          Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om)))
        ≤ ((9*J : ℕ) : ℝ) * (Cr * Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1))))) :=
          (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun e he => each j hj e he).trans_eq tot
      _ ≤ lvX om (l + 9*(J+1)) / ((1-om) * Real.log 2) *
            (Cr * Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1))))) :=
          mul_le_mul_of_nonneg_right hJ (mul_pos hCr (Real.exp_pos _)).le
      _ = Cr / ((1-om) * Real.log 2) *
            (lvX om (l + 9*(J+1)) * Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1))))) := by ring
      _ ≤ Cr / ((1-om) * Real.log 2) *
            ((2/(cr / 2^18)) * Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1)) / 2))) :=
          mul_le_mul_of_nonneg_left m hCβ
      _ = Cr * (2/(cr / 2^18)) / ((1-om) * Real.log 2) *
            Real.exp (-(cr / 2^18 * lvX om (l + 9*(J+1)) / 2)) := by ring
      _ ≤ Cr * (2/(cr / 2^18)) / ((1-om) * Real.log 2) *
            Real.exp (-(min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)))) :=
          mul_le_mul_of_nonneg_left h₃ hT.le
  calc _ ≤ 18 * Real.exp (-(min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)))) +
        Cr * (2/(cr / 2^18)) / ((1-om) * Real.log 2) *
          Real.exp (-(min (1/1024) (cr / 2^18 / 2) * lvX om (l + 9*(J+1)))) := add_le_add t₁ t₂
    _ = _ := by ring

/-! ### The loss -/

lemma lvRad_pow (K : ℝ) (l J : ℕ) : lvRad (K * 2^l) J = K * 2^(l + 9*J) := by
  unfold lvRad
  rw [show (512:ℝ) = 2^9 by norm_num, ← pow_mul, pow_add]
  ring

lemma lvLoss_le {ρ₀ : ℝ} (hρ : 1 ≤ ρ₀) (J : ℕ) : lvLoss ρ₀ J ≤ 2540 * lvRad ρ₀ J := by
  have h₁ := lvWide_le hρ J
  have h₂ := lvDepth_le hρ J
  have h₃ := lvRad_one hρ J
  unfold lvLoss
  linarith

/-! ### Summability -/

lemma lvX_summable (hom1 : om < 1) {c₃ : ℝ} (hc₃ : 0 < c₃) (l : ℕ) :
    Summable fun J : ℕ => Real.exp (-(c₃ * lvX om (l + 9*J))) := by
  have hβ : 0 < 1 - om := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq : Real.exp (-(c₃ * (1-om) * Real.log 2)) < 1 := by
    have := mul_pos (mul_pos hc₃ hβ) hlog
    exact (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero
  refine Summable.of_nonneg_of_le (fun J => (Real.exp_pos _).le) (fun J => ?_)
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq)
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have g := lvX_ge (om := om) (l + 9*J)
  have gl : (J:ℝ) ≤ ((l + 9*J : ℕ) : ℝ) := by exact_mod_cast (by omega : J ≤ l + 9*J)
  have h₁ := mul_le_mul_of_nonneg_right gl (mul_pos hβ hlog).le
  have h₂ : c₃ * ((J:ℝ) * ((1-om) * Real.log 2)) ≤ c₃ * lvX om (l + 9*J) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hc₃.le
  nlinarith

/-! ### The count of the entries up to a level -/

/-- The number of entries with an open gate at the levels up to lam that the
list allows. -/
def lvCount (K : ℝ) (lam : ℕ) : ℕ := ∑ l ∈ Finset.range (lam+1), ⌈K * (1 + (2:ℝ)^l)^K⌉₊

/-- The count is absorbed by half of the exponent. -/
theorem count_absorb (hom : 0 < om) (hom1 : om < 1) {K C₃ c₃ : ℝ} (hK : 1 ≤ K) (hC₃ : 0 < C₃)
    (hc₃ : 0 < c₃) :
    ∃ A : ℝ, 0 < A ∧ ∀ lam : ℕ,
      2 * (C₃ * Real.exp (-(c₃ * lvX om lam))) * (lvCount K lam : ℝ) ≤
        A * Real.exp (-(c₃/2 * lvX om lam)) := by
  have hβ : 0 < 1 - om := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK0 : 0 ≤ K := by linarith
  set m := ⌈K / (1-om)⌉₊ with hm
  set L := 1 + 1 / ((1-om) * Real.log 2) with hL
  have hLpos : 0 < L := by
    have : 0 < 1 / ((1-om) * Real.log 2) := one_div_pos.2 (mul_pos hβ hlog)
    rw [hL]; linarith
  have h2K : 0 < (2:ℝ)^K := Real.rpow_pos_of_pos two_pos K
  refine ⟨2 * C₃ * (L * (K * 2^K + 1)) * ((m+1).factorial * (2/c₃)^(m+1)),by positivity,
    fun lam => ?_⟩
  have hX1 := lvX_one hom1 lam
  have hX0 : 0 ≤ lvX om lam := by linarith
  -- one summand of the count
  have term : ∀ l ∈ Finset.range (lam+1),
      ((⌈K * (1 + (2:ℝ)^l)^K⌉₊ : ℕ) : ℝ) ≤ (K * 2^K + 1) * lvX om lam ^ m := by
    intro l hl
    have hl' : l ≤ lam := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have h₁ : (1 + (2:ℝ)^l) ≤ 2 * 2^lam := by
      have : (2:ℝ)^l ≤ 2^lam := pow_le_pow_right₀ one_le_two hl'
      have : (1:ℝ) ≤ 2^lam := one_le_pow₀ one_le_two
      linarith
    have h₂ : (1 + (2:ℝ)^l)^K ≤ (2 * 2^lam)^K := Real.rpow_le_rpow (by positivity) h₁ hK0
    have h₃ : ((2:ℝ) * 2^lam)^K = 2^K * ((2:ℝ)^lam)^K :=
      Real.mul_rpow zero_le_two (by positivity)
    have h₄ : ((2:ℝ)^lam)^K ≤ lvX om lam ^ m := by
      have e₁ : ((2:ℝ)^lam)^K = lvX om lam ^ (K / (1-om)) := by
        unfold lvX
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        congr 1
        field_simp
      rw [e₁, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (Nat.le_ceil _)
    have h₅ : (1:ℝ) ≤ lvX om lam ^ m := one_le_pow₀ hX1
    have h₆ := (Nat.ceil_lt_add_one (show 0 ≤ K * (1 + (2:ℝ)^l)^K by positivity)).le
    have h₇ : K * (1 + (2:ℝ)^l)^K ≤ K * (2^K * lvX om lam ^ m) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      rw [h₃] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_left h₄ h2K.le)
    nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < K) h2K) (by linarith : (0:ℝ) < lvX om lam ^ m)]
  have cnt : (lvCount K lam : ℝ) ≤ L * (K * 2^K + 1) * lvX om lam ^ (m+1) := by
    have s₁ : (lvCount K lam : ℝ) ≤ ((lam+1 : ℕ) : ℝ) * ((K * 2^K + 1) * lvX om lam ^ m) := by
      unfold lvCount
      push_cast
      refine (Finset.sum_le_sum term).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have s₂ : ((lam+1 : ℕ) : ℝ) ≤ L * lvX om lam := by
      have g := lvX_ge (om := om) lam
      have : (lam:ℝ) ≤ lvX om lam / ((1-om) * Real.log 2) := by
        rw [le_div_iff₀ (mul_pos hβ hlog)]
        nlinarith
      rw [hL, add_mul, one_div, inv_mul_eq_div]
      push_cast
      linarith
    have s₃ : 0 ≤ (K * 2^K + 1) * lvX om lam ^ m := by positivity
    calc (lvCount K lam : ℝ) ≤ ((lam+1 : ℕ) : ℝ) * ((K * 2^K + 1) * lvX om lam ^ m) := s₁
      _ ≤ L * lvX om lam * ((K * 2^K + 1) * lvX om lam ^ m) := mul_le_mul_of_nonneg_right s₂ s₃
      _ = L * (K * 2^K + 1) * lvX om lam ^ (m+1) := by rw [pow_succ]; ring
  have half := SpatialTest.pow_le_exp_half hc₃ hX0 (m+1)
  have e₁ : -(c₃/2 * lvX om lam) = -(c₃ * lvX om lam / 2) := by ring
  rw [e₁]
  calc 2 * (C₃ * Real.exp (-(c₃ * lvX om lam))) * (lvCount K lam : ℝ)
      ≤ 2 * (C₃ * Real.exp (-(c₃ * lvX om lam))) * (L * (K * 2^K + 1) * lvX om lam ^ (m+1)) :=
        mul_le_mul_of_nonneg_left cnt (by positivity)
    _ = 2 * C₃ * (L * (K * 2^K + 1)) * (lvX om lam ^ (m+1) * Real.exp (-(c₃ * lvX om lam))) := by
        ring
    _ ≤ 2 * C₃ * (L * (K * 2^K + 1)) *
          (((m+1).factorial * (2/c₃)^(m+1)) * Real.exp (-(c₃ * lvX om lam / 2))) :=
        mul_le_mul_of_nonneg_left half (by positivity)
    _ = 2 * C₃ * (L * (K * 2^K + 1)) * ((m+1).factorial * (2/c₃)^(m+1)) *
          Real.exp (-(c₃ * lvX om lam / 2)) := by ring

end Competition

end TetrominoDeposition.Cell
