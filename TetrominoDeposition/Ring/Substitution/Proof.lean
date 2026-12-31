/-
Le Chen. Row 8B: proof of `Ring.Substitution`.
Factors: μ = min(1, a, 1/A), c = min(k,1) μ³, C = max(K,1)/μ³.
Cutoff: L₁ = max L₀ (⌈s⌉ + ⌈B(s)²⌉ + 1), so L > B(s)² and no match lies below s.
Every scale is a monomial in u = t^(1/3), θ = T^(1/3) and m = √L.
-/
module

public import TetrominoDeposition.Ring.Substitution.Rows

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Crossover

universe u

namespace Substitution

/-- The four row cases, after the substitution t = u³, T = θ³, L = m². -/
lemma rows {D V U W t T l u θ m μ k K c C : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hu : 0 < u) (hθ : 0 < θ) (hm : 0 < m) (hW : 0 ≤ W)
    (hsq1 : μ * θ^2 ≤ m^2) (hsq2 : μ * m^2 ≤ θ^2) (hWl : μ * u^2 ≤ W) (hWu : W * μ ≤ u^2)
    (ht : t = u^3) (hT : T = θ^3) (hl : l = m^2)
    (hk : 0 ≤ k) (hK : 0 ≤ K) (hc : c ≤ k * μ^3) (hC : K ≤ C * μ^3)
    (r1 : t ≤ T → bounds k K D W ∧ bounds k K V W ∧ bounds k K U (W^2/l))
    (r2 : T ≤ t → bounds k K D l ∧ bounds k K V (l*t/T) ∧ bounds k K U (l*t/T)) :
    (t ≤ m^3 → bounds c C D (u^2) ∧ bounds c C V (u^2) ∧ bounds c C U (u^4/l)) ∧
    (m^3 ≤ t → bounds c C D l ∧ bounds c C V (t/m) ∧ bounds c C U (t/m)) := by
  subst ht hT hl
  have hθm := lin_of_sq hμ hμ1 hm.le hsq1
  have hmθ := lin_of_sq hμ hμ1 hθ.le hsq2
  have N : ∀ {x y z : ℝ}, bounds k K x y → near μ y z → 0 ≤ z → bounds c C x z :=
    fun h hn hz => bounds_of_near hμ hk hK hz hc hC h hn
  have three : (3 : ℕ) ≠ 0 := by norm_num
  constructor
  · intro htm
    have hum : u ≤ m := (pow_le_pow_iff_left₀ hu.le hm.le three).1 htm
    rcases le_total (u^3) (θ^3) with h | h
    · obtain ⟨d, v, w⟩ := r1 h
      have nW : near μ W (u^2) := by apply near_W <;> assumption
      exact ⟨N d nW (by positivity), N v nW (by positivity),
        N w (by apply near_W2 <;> assumption) (by positivity)⟩
    · have hθu : θ ≤ u := (pow_le_pow_iff_left₀ hθ.le hu.le three).1 h
      obtain ⟨d, v, w⟩ := r2 h
      exact ⟨N d (by apply near_l_u2 (θ := θ) <;> assumption) (by positivity),
        N v (by apply near_rate_u2 (θ := θ) <;> assumption) (by positivity),
        N w (by apply near_rate_u4 (θ := θ) <;> assumption) (by positivity)⟩
  · intro hmt
    have hmu : m ≤ u := (pow_le_pow_iff_left₀ hm.le hu.le three).1 hmt
    rcases le_total (u^3) (θ^3) with h | h
    · have huθ : u ≤ θ := (pow_le_pow_iff_left₀ hu.le hθ.le three).1 h
      obtain ⟨d, v, w⟩ := r1 h
      exact ⟨N d (by apply near_W_l (θ := θ) (u := u) <;> assumption) (by positivity),
        N v (by apply near_W_late (θ := θ) <;> assumption) (by positivity),
        N w (by apply near_W2_late (θ := θ) <;> assumption) (by positivity)⟩
    · obtain ⟨d, v, w⟩ := r2 h
      have nr : near μ (m^2 * u^3 / θ^3) (u^3 / m) := by apply near_rate_late <;> assumption
      exact ⟨N d (near_refl hμ hμ1 (by positivity)) (by positivity),
        N v nr (by positivity), N w nr (by positivity)⟩

/-- x^(n/3) as the n-th power of the cube root. -/
lemma rpow_third {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (q : ℝ) (hq : q = n / 3) :
    x^q = (x^(1/3:ℝ))^n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hq]
  congr 1
  ring

end Substitution

open Substitution in
theorem substitution : Substitution.{u} := by
  intro B L₀ s₇ s₈ k K a A hL₀ hs₇ hk hkK hBpos hBmono hs₈ ha haA h8A
  dsimp only
  set s := max s₇ s₈ with hs_def
  have hs7 : s₇ ≤ s := le_max_left _ _
  have hs8 : s₈ ≤ s := le_max_right _ _
  have hs1 : 1 ≤ s := hs₇.trans hs7
  have hA : 0 < A := ha.trans_le haA
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = min 1 (min a (1/A)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; positivity
  have hμ1 : μ ≤ 1 := by rw [hμdef]; exact min_le_left _ _
  have hμa : μ ≤ a := by rw [hμdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hAμ : A * μ ≤ 1 := by
    have h : μ ≤ 1/A := by rw [hμdef]; exact (min_le_right _ _).trans (min_le_right _ _)
    calc A * μ ≤ A * (1/A) := mul_le_mul_of_nonneg_left h hA.le
      _ = 1 := by field_simp
  have hμ3 : 0 < μ^3 := pow_pos hμ 3
  have hμ31 : μ^3 ≤ 1 := pow_le_one₀ hμ.le hμ1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min k 1 * μ^3 := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max K 1 / μ^3 := ⟨_, rfl⟩
  have hc1 : c ≤ k * μ^3 := by rw [hcdef]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hμ3.le
  have hc2 : c ≤ 1 * μ^3 := by rw [hcdef]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hμ3.le
  have hCμ : C * μ^3 = max K 1 := by rw [hCdef, div_mul_cancel₀ _ hμ3.ne']
  have hC1 : K ≤ C * μ^3 := hCμ ▸ le_max_left _ _
  have hC2 : (1:ℝ) ≤ C * μ^3 := hCμ ▸ le_max_right _ _
  have hC0 : 0 < C := by rw [hCdef]; positivity
  refine ⟨max L₀ (⌈s⌉₊ + ⌈(B s)^2⌉₊ + 1), c, C, le_max_left _ _, by rw [hcdef]; positivity,
    hc1.trans (mul_le_of_le_one_right hk.le hμ31),
    hC1.trans (mul_le_of_le_one_right hC0.le hμ31), ?_⟩
  intro L _ hL
  have hcast : (⌈s⌉₊ + ⌈(B s)^2⌉₊ + 1 : ℕ) ≤ L := (le_max_right _ _).trans hL
  have hLr : s + (B s)^2 + 1 ≤ (L:ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcast
    push_cast at h
    linarith [Nat.le_ceil s, Nat.le_ceil ((B s)^2)]
  have hL1 : 1 ≤ (L:ℝ) := by nlinarith [sq_nonneg (B s)]
  obtain ⟨m, hm⟩ : ∃ m, m = Real.sqrt (L:ℝ) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact Real.sqrt_pos.2 (by linarith)
  have hm2 : (L:ℝ) = m^2 := by rw [hm, Real.sq_sqrt (by linarith)]
  have hm1 : 1 ≤ m := by nlinarith
  have h32 : (L:ℝ)^(3/2:ℝ) = m^3 := by
    rw [hm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h32, ← hm, hm2]
  refine ⟨by nlinarith [sq_nonneg (B s)], ?_⟩
  intro T hT7 hBT
  have hTs : s ≤ T := by
    by_contra h
    have hle : B T ≤ B s := hBmono (Set.mem_Ici.2 hT7) (Set.mem_Ici.2 hs7) (not_le.1 h).le
    have : (B T)^2 ≤ (B s)^2 := pow_le_pow_left₀ (hBpos T hT7).le hle 2
    linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = T^(1/3:ℝ) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact Real.rpow_pos_of_pos hT0 _
  have hT3 : T = θ^3 := by rw [hθ, ← rpow_third hT0.le 3 1 (by norm_num), Real.rpow_one]
  have hT23 : T^(2/3:ℝ) = θ^2 := by rw [hθ, rpow_third hT0.le 2 _ (by norm_num)]
  have h8 := h8A T (hs8.trans hTs)
  rw [hBT, hT23] at h8
  obtain ⟨hsq1, hsq2'⟩ := mu_bounds (by positivity) hμa hAμ hμ h8
  have hsq2 : μ * m^2 ≤ θ^2 := by rw [mul_comm]; exact hsq2'
  have hθm := lin_of_sq hμ hμ1 hm0.le hsq1
  have hmθ := lin_of_sq hμ hμ1 hθ0.le hsq2
  have N : ∀ {x y z : ℝ}, bounds k K x y → near μ y z → 0 ≤ z → bounds c C x z :=
    fun h hn hz => bounds_of_near hμ hk.le (hk.le.trans hkK) hz hc1 hC1 h hn
  have N1 : ∀ {x y z : ℝ}, bounds 1 1 x y → near μ y z → 0 ≤ z → bounds c C x z :=
    fun h hn hz => bounds_of_near hμ zero_le_one zero_le_one hz hc2 hC2 h hn
  refine ⟨hTs, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : bounds 1 1 T (θ^3) := by rw [hT3]; constructor <;> linarith
    exact N1 h1 (by apply near_T <;> assumption) (by positivity)
  · intro gap hgap
    rw [hT3] at hgap
    have hg : gap = m / θ^3 := by
      rw [eq_div_iff (by positivity), mul_comm]; exact hgap
    have ng : near μ (m / θ^3) (1 / m^2) := by apply near_gap <;> assumption
    refine ⟨N1 (by rw [hg]; constructor <;> linarith) ng (by positivity), ?_⟩
    intro x y hx hxy hy
    rw [hg] at hx hy
    have bx : bounds k K x (m / θ^3) := by constructor <;> linarith
    have byy : bounds k K y (m / θ^3) := by constructor <;> linarith
    exact ⟨N bx ng (by positivity), N byy ng (by positivity)⟩
  · intro x hx
    rw [hT3] at hx
    exact N hx (by apply near_rate1 <;> assumption) (by positivity)
  · intro x hx
    rw [hT3] at hx
    exact N hx (by apply near_rate2 <;> assumption) (by positivity)
  · intro t ht Ω _ P _ H hST
    have ht0 : 0 < t := by linarith
    obtain ⟨v, hv⟩ : ∃ v, v = t^(1/3:ℝ) := ⟨_, rfl⟩
    have hv0 : 0 < v := by rw [hv]; exact Real.rpow_pos_of_pos ht0 _
    have ht3 : t = v^3 := by rw [hv, ← rpow_third ht0.le 3 1 (by norm_num), Real.rpow_one]
    have h23 : t^(2/3:ℝ) = v^2 := by rw [hv, rpow_third ht0.le 2 _ (by norm_num)]
    have h43 : t^(4/3:ℝ) = v^4 := by rw [hv, rpow_third ht0.le 4 _ (by norm_num)]
    have hW8 := h8A t (hs8.trans ht)
    rw [h23] at hW8
    obtain ⟨hWl, hWu⟩ := mu_bounds (by positivity) hμa hAμ hμ hW8
    dsimp only [ScaleTable] at hST
    obtain ⟨i1, i2, i3, r1, r2⟩ := hST
    dsimp only [table]
    rw [h23, h43, ← hm, h32]
    exact ⟨i1, i2, i3, rows hμ hμ1 hv0 hθ0 hm0 (by positivity) hsq1 hsq2 hWl hWu ht3 hT3 hm2
      hk.le (hk.le.trans hkK) hc1 hC1 r1 r2⟩

end TetrominoDeposition.Ring
