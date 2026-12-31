/-
Le Chen. The numbers of L:mix-shell-path, L:mix-shell-ends and L:mix-shell-offers: bounds that
are polynomials in K and B, terms that vanish as the time tolerance goes to zero, and the
sizes n from which on all lengths are allowed. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RadiusOffers
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Mix.Radii

/-! ### Polynomials in two variables -/

/-- F is nonnegative and at most a polynomial in K + B, for K, B ≥ 1. -/
def Poly₂ (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ K B, 1 ≤ K → 1 ≤ B → 0 ≤ F K B) ∧
    ∃ (M : ℝ) (g : ℕ), 1 ≤ M ∧ ∀ K B, 1 ≤ K → 1 ≤ B → F K B ≤ M * (1 + K + B) ^ g

namespace Poly₂

variable {F G : ℝ → ℝ → ℝ}

lemma const {c : ℝ} (hc : 0 ≤ c) : Poly₂ fun _ _ => c :=
  ⟨fun _ _ _ _ => hc, max 1 c, 0, le_max_left _ _, fun _ _ _ _ => by
    rw [pow_zero, mul_one]; exact le_max_right _ _⟩

lemma fst : Poly₂ fun K _ => K :=
  ⟨fun K _ hK _ => by linarith, 1, 1, le_rfl, fun K B _ hB => by
    rw [pow_one, one_mul]; linarith⟩

lemma snd : Poly₂ fun _ B => B :=
  ⟨fun _ B _ hB => by linarith, 1, 1, le_rfl, fun K B hK _ => by
    rw [pow_one, one_mul]; linarith⟩

lemma add (hF : Poly₂ F) (hG : Poly₂ G) : Poly₂ fun K B => F K B + G K B := by
  obtain ⟨hF0, M, g, hM, h⟩ := hF
  obtain ⟨hG0, M', g', hM', h'⟩ := hG
  refine ⟨fun K B hK hB => add_nonneg (hF0 K B hK hB) (hG0 K B hK hB), M + M', g + g',
    by linarith, fun K B hK hB => ?_⟩
  have h1 : (1:ℝ) ≤ 1 + K + B := by linarith
  have e₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_right g g'))
    (show 0 ≤ M by linarith)
  have e₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_left g' g))
    (show 0 ≤ M' by linarith)
  linarith [h K B hK hB, h' K B hK hB]

lemma mul (hF : Poly₂ F) (hG : Poly₂ G) : Poly₂ fun K B => F K B * G K B := by
  obtain ⟨hF0, M, g, hM, h⟩ := hF
  obtain ⟨hG0, M', g', hM', h'⟩ := hG
  refine ⟨fun K B hK hB => mul_nonneg (hF0 K B hK hB) (hG0 K B hK hB), M * M', g + g',
    one_le_mul_of_one_le_of_one_le hM hM', fun K B hK hB => ?_⟩
  have h1 : (0:ℝ) ≤ 1 + K + B := by linarith
  calc F K B * G K B ≤ M * (1 + K + B) ^ g * (M' * (1 + K + B) ^ g') :=
        mul_le_mul (h K B hK hB) (h' K B hK hB) (hG0 K B hK hB) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma pow (hF : Poly₂ F) (n : ℕ) : Poly₂ fun K B => F K B ^ n := by
  induction n with
  | zero => simpa using const zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hF

lemma mono (hG : Poly₂ G) (h0 : ∀ K B, 1 ≤ K → 1 ≤ B → 0 ≤ F K B)
    (h : ∀ K B, 1 ≤ K → 1 ≤ B → F K B ≤ G K B) : Poly₂ F := by
  obtain ⟨-, M, g, hM, h'⟩ := hG
  exact ⟨h0, M, g, hM, fun K B hK hB => (h K B hK hB).trans (h' K B hK hB)⟩

lemma log (hF : Poly₂ F) : Poly₂ fun K B => Real.log (3 + F K B) :=
  ((const (show (0:ℝ) ≤ 2 by norm_num)).add hF).mono
    (fun K B hK hB => Real.log_nonneg (by linarith [hF.1 K B hK hB]))
    fun K B hK hB => by
      have h := hF.1 K B hK hB
      linarith [Real.log_le_sub_one_of_pos (show 0 < 3 + F K B by linarith)]

variable {M f γ W v C D : ℝ} {k : ℕ}

lemma low (hM : 1 ≤ M) (hv : 0 ≤ v) (hF : Poly₂ F) : Poly₂ fun K B => lowCost M v k (F K B) := by
  have h0 : ∀ K B, 1 ≤ K → 1 ≤ B → 0 ≤ Real.log (2 + M * (1 + F K B)) := fun K B hK hB => by
    have h := hF.1 K B hK hB
    exact Real.log_nonneg (by nlinarith)
  have hM0 : 0 ≤ M := by linarith
  refine ((const hM0).mul (((const hv).add ((const zero_le_one).add ((const hM0).mul
    ((const zero_le_one).add hF)))).pow k)).mono (fun K B hK hB => ?_) fun K B hK hB => ?_
  · have := h0 K B hK hB
    unfold lowCost; positivity
  · have h := hF.1 K B hK hB
    have h1 := h0 K B hK hB
    have h2 : 0 ≤ M * (1 + F K B) := by positivity
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 2 + M * (1 + F K B) by linarith)
    unfold lowCost
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k) hM0

lemma rng (hM : 1 ≤ M) (hv : 0 ≤ v) (hf : 0 < f) (hW : 0 ≤ W) (hF : Poly₂ F) (hG : Poly₂ G) :
    Poly₂ fun K B => range M f γ W v k (F K B) (G K B) := by
  have hM0 : 0 ≤ M := by linarith
  have h := ((const hM0).mul ((const zero_le_one).add hF)).add
    ((hG.add (const (show 0 ≤ M * v ^ k * W ^ γ by positivity))).mul
      (const (inv_nonneg.2 hf.le)))
  simpa only [range, div_eq_mul_inv] using h

lemma pc (hM : 1 ≤ M) (hv : 0 ≤ v) (hf : 0 < f) (hW : 0 ≤ W) (hF : Poly₂ F) (hG : Poly₂ G) :
    Poly₂ fun K B => pieceCost M f γ W v k (F K B) (G K B) := by
  have h := hG.add (((const (show (0:ℝ) ≤ 3 by norm_num)).mul
    ((rng (γ := γ) (k := k) hM hv hf hW hF hG).low (k := k) hM hv)).mul
      (const (show 0 ≤ W ^ γ by positivity)))
  simpa only [pieceCost] using h

lemma free (hM : 1 ≤ M) (hf : 0 < f) (hC : 0 ≤ C) (hW : 0 ≤ W) (hD : 0 ≤ D) :
    Poly₂ fun K _ => freeRange M f C W D k K := by
  have hM0 : 0 ≤ M := by linarith
  have h := ((const hM0).mul ((const zero_le_one).add fst)).add
    ((((const (show 0 ≤ 1 + 2 * (C * W) by positivity)).add ((const hM0).mul
      (((const zero_le_one).add ((const (show 0 ≤ 2 * D by positivity)).mul
        ((const zero_le_one).add fst))).pow k))).add (const hM0)).mul (const (inv_nonneg.2 hf.le)))
  simpa only [freeRange, div_eq_mul_inv] using h

lemma link {Z : ℝ} {m : ℕ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hM : 0 ≤ M) (hZ : 0 ≤ Z) :
    Poly₂ fun K _ => linkCost C W M Z m k K := by
  have h := ((const (show 0 ≤ 2 * C * W by positivity)).mul (((const zero_le_one).add
    (((const (show (0:ℝ) ≤ 2 by norm_num)).mul fst).mul (const hW))).pow m)).add
      ((const hM).mul (((const hZ).add fst.log).pow k))
  simpa only [linkCost] using h

end Poly₂

/-! ### Terms that vanish with the time tolerance -/

/-- A property of all small positive numbers. -/
def Small (Q : ℝ → Prop) : Prop := ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ h, 0 < h → h ≤ δ → Q h

lemma Small.and {P Q : ℝ → Prop} (hP : Small P) (hQ : Small Q) : Small fun h => P h ∧ Q h := by
  obtain ⟨δ, h₁, h₂, h₃⟩ := hP
  obtain ⟨δ', h₁', h₂', h₃'⟩ := hQ
  exact ⟨min δ δ', lt_min h₁ h₁', (min_le_left _ _).trans h₂, fun h h0 hh =>
    ⟨h₃ h h0 (hh.trans (min_le_left _ _)), h₃' h h0 (hh.trans (min_le_right _ _))⟩⟩

lemma small_lt {c : ℝ} (hc : 0 < c) : Small fun h => h < c :=
  ⟨min 1 (c / 2), by positivity, min_le_left _ _, fun h _ hh => by
    have := hh.trans (min_le_right _ _); linarith⟩

lemma small_pow {c : ℝ} (hc : 0 < c) (Q : ℝ) {η : ℝ} (hη : 0 < η) :
    Small fun h => Q * h ^ c ≤ η := by
  have hq : 0 < η / (|Q| + 1) := by positivity
  refine ⟨min 1 ((η / (|Q| + 1)) ^ (1 / c)), by positivity, min_le_left _ _, fun h h0 hh => ?_⟩
  have h1 : h ^ c ≤ η / (|Q| + 1) := by
    calc h ^ c ≤ ((η / (|Q| + 1)) ^ (1 / c)) ^ c :=
          Real.rpow_le_rpow h0.le (hh.trans (min_le_right _ _)) hc.le
      _ = _ := by rw [← Real.rpow_mul hq.le, one_div_mul_cancel hc.ne', Real.rpow_one]
  have h2 : 0 ≤ h ^ c := by positivity
  calc Q * h ^ c ≤ (|Q| + 1) * h ^ c :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self Q]) h2
    _ ≤ (|Q| + 1) * (η / (|Q| + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = η := by field_simp

section Budget

variable {κ Z τ J : ℝ} {k : ℕ}

/-- The logarithm of 1 / τ is part of the budget. -/
lemma log_budget (hκ : 0 < κ) (hJ : 0 ≤ J) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    0 ≤ Real.log (3 + J / τ) ∧
      Z * (1 / τ) ^ κ + Real.log (3 + J / τ) ≤ (Z + Real.log (3 + J) + 1 / κ) * (1 / τ) ^ κ := by
  have h1 : 1 ≤ 1 / τ := (one_le_div hτ).2 hτ1
  have hv : 1 ≤ (1 / τ) ^ κ := Real.one_le_rpow h1 hκ.le
  have hJτ : 0 ≤ J / τ := by positivity
  have hl : 0 ≤ Real.log (3 + J) := Real.log_nonneg (by linarith)
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have h2 : Real.log (3 + J / τ) ≤ Real.log (3 + J) + Real.log (1 / τ) := by
    rw [← Real.log_mul (by linarith) (by positivity)]
    refine Real.log_le_log (by linarith) ?_
    calc 3 + J / τ ≤ 3 * (1 / τ) + J * (1 / τ) := by
          have : J / τ = J * (1 / τ) := by ring
          linarith
      _ = _ := by ring
  have h3 := Real.log_le_rpow_div (show 0 ≤ 1 / τ by positivity) hκ
  have h4 := mul_le_mul_of_nonneg_left hv hl
  have h5 : (1 / τ) ^ κ / κ = 1 / κ * (1 / τ) ^ κ := by ring
  linarith

/-- A power of the budget against a power of τ. -/
lemma budget_small {α₀ : ℝ} {q : ℕ} (hq : κ * q < α₀) (Q : ℝ) {η : ℝ} (hη : 0 < η) :
    Small fun τ => Q * ((1 / τ) ^ κ) ^ q * τ ^ α₀ ≤ η := by
  obtain ⟨δ, h₁, h₂, h₃⟩ := small_pow (show 0 < α₀ - κ * q by linarith) Q hη
  refine ⟨δ, h₁, h₂, fun τ h0 hh => le_trans (le_of_eq ?_) (h₃ τ h0 hh)⟩
  rw [← Real.rpow_mul_natCast (by positivity), one_div, Real.inv_rpow h0.le, ← Real.rpow_neg h0.le,
    mul_assoc, ← Real.rpow_add h0]
  congr 2; ring

variable {C W M B₁ H R α₀ η : ℝ} {m m₁ : ℕ}

/-- The change at one end vanishes with its length. -/
lemma end_small (hκ : 0 < κ) (hZ : 1 ≤ Z) (hC : 0 ≤ C) (hW : 0 ≤ W) (hM : 0 ≤ M) (hB₁ : 0 ≤ B₁)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hq : κ * ((k * (m + m₁ + 1) : ℕ) : ℝ) < α₀) (hη : 0 < η) :
    Small fun τ => endCost C W M B₁ H τ (Z * (1 / τ) ^ κ) m m₁ k * (R * τ ^ α₀) ≤ η := by
  let Q := 2 * C * W * (1 + (B₁ * Z ^ k + 1) * W) ^ m +
    M * (Z + Real.log (3 + (H + 1)) + 1 / κ) ^ k + B₁ * Z ^ (k * m₁)
  obtain ⟨δ, h₁, h₂, h₃⟩ := budget_small hq (Q * R) hη
  refine ⟨δ, h₁, h₂, fun τ h0 hh => le_trans ?_ (h₃ τ h0 hh)⟩
  have hτ1 := hh.trans h₂
  let v := (1 / τ) ^ κ
  have hv : 1 ≤ v := Real.one_le_rpow ((one_le_div h0).2 hτ1) hκ.le
  obtain ⟨l₀, l₁⟩ := log_budget (Z := Z) hκ (show 0 ≤ H + 1 by linarith) h0 hτ1
  have hl : 0 ≤ Real.log (3 + (H + 1)) := Real.log_nonneg (by linarith)
  have hvk : 1 ≤ v ^ k := one_le_pow₀ hv
  have p₁ : v ^ (k * m) ≤ v ^ (k * (m + m₁ + 1)) :=
    pow_le_pow_right₀ hv (Nat.mul_le_mul_left k (by omega))
  have p₂ : v ^ k ≤ v ^ (k * (m + m₁ + 1)) :=
    pow_le_pow_right₀ hv (Nat.le_mul_of_pos_right k (by omega))
  have p₃ : v ^ (k * m₁) ≤ v ^ (k * (m + m₁ + 1)) :=
    pow_le_pow_right₀ hv (Nat.mul_le_mul_left k (by omega))
  have t₁ : (1 + (B₁ * (Z * v) ^ k + 1) * W) ^ m ≤
      (1 + (B₁ * Z ^ k + 1) * W) ^ m * v ^ (k * (m + m₁ + 1)) := by
    calc _ ≤ ((1 + (B₁ * Z ^ k + 1) * W) * v ^ k) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ m
          rw [mul_pow]
          have := mul_le_mul_of_nonneg_left hvk (show 0 ≤ 1 + W by linarith)
          linarith
      _ = (1 + (B₁ * Z ^ k + 1) * W) ^ m * v ^ (k * m) := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left p₁ (by positivity)
  have t₂ : (Z * v + Real.log (3 + (H + 1) / τ)) ^ k ≤
      (Z + Real.log (3 + (H + 1)) + 1 / κ) ^ k * v ^ (k * (m + m₁ + 1)) := by
    calc _ ≤ ((Z + Real.log (3 + (H + 1)) + 1 / κ) * v) ^ k :=
          pow_le_pow_left₀ (by positivity) l₁ k
      _ = _ := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left p₂ (by positivity)
  have t₃ : (Z * v) ^ (k * m₁) ≤ Z ^ (k * m₁) * v ^ (k * (m + m₁ + 1)) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left p₃ (by positivity)
  have hE : endCost C W M B₁ H τ (Z * v) m m₁ k ≤ Q * v ^ (k * (m + m₁ + 1)) := by
    have e₁ := mul_le_mul_of_nonneg_left t₁ (show 0 ≤ 2 * C * W by positivity)
    have e₂ := mul_le_mul_of_nonneg_left t₂ hM
    have e₃ := mul_le_mul_of_nonneg_left t₃ hB₁
    unfold endCost; simp only [Q]
    linarith
  calc _ ≤ Q * v ^ (k * (m + m₁ + 1)) * (R * τ ^ α₀) :=
        mul_le_mul_of_nonneg_right hE (by positivity)
    _ = _ := by simp only [v]; ring

/-- The cost of a return vanishes with its length. -/
lemma return_small {K : ℝ} (hκ : 0 < κ) (hZ : 1 ≤ Z) (hC : 0 ≤ C) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hq : κ * k < α₀) (hη : 0 < η) :
    Small fun h => (2 * C * W + M * (Z * (1 / h) ^ κ + Real.log (3 + K / h)) ^ k) *
      (R * h ^ α₀) ≤ η := by
  let Q := 2 * C * W + M * (Z + Real.log (3 + K) + 1 / κ) ^ k
  obtain ⟨δ, h₁, h₂, h₃⟩ := budget_small hq (Q * R) hη
  refine ⟨δ, h₁, h₂, fun τ h0 hh => le_trans ?_ (h₃ τ h0 hh)⟩
  have hτ1 := hh.trans h₂
  let v := (1 / τ) ^ κ
  have hv : 1 ≤ v := Real.one_le_rpow ((one_le_div h0).2 hτ1) hκ.le
  obtain ⟨l₀, l₁⟩ := log_budget (Z := Z) hκ hK h0 hτ1
  have hvk : 1 ≤ v ^ k := one_le_pow₀ hv
  have hE : 2 * C * W + M * (Z * v + Real.log (3 + K / τ)) ^ k ≤ Q * v ^ k := by
    have e₁ := le_mul_of_one_le_right (show 0 ≤ 2 * C * W by positivity) hvk
    have e₂ := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) l₁ k).trans_eq
      (mul_pow _ _ _)) hM
    simp only [Q]; linarith
  calc _ ≤ Q * v ^ k * (R * τ ^ α₀) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = _ := by simp only [v]; ring

end Budget

/-! ### Large sizes -/

lemma large_power {ξ : ℝ} (hξ : 0 < ξ) (c : ℝ) :
    ∃ n₀ : ℝ, 2 ≤ n₀ ∧ ∀ n, n₀ ≤ n → c ≤ n ^ (ξ / 2) := by
  obtain ⟨n₁, h⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (show 0 < ξ / 2 by positivity)).eventually_ge_atTop c)
  exact ⟨max 2 n₁, le_max_left _ _, fun n hn => h n ((le_max_right _ _).trans hn)⟩

lemma large_slow {ξ ν rs : ℝ} (hξ : 0 < ξ) (hν : 0 < ν) (hrs : 0 < rs) (Q : ℝ) :
    ∃ n₀ : ℝ, 2 ≤ n₀ ∧ ∀ n s : ℝ, n₀ ≤ n → n ^ (ξ / 2) ≤ s → Q * (rs / s) ^ ν < 1 := by
  obtain ⟨δ, h₁, -, h₂⟩ := small_pow hν Q (show (0:ℝ) < 1 / 2 by norm_num)
  obtain ⟨n₀, hn₀, h⟩ := large_power hξ (rs / δ)
  refine ⟨n₀, hn₀, fun n s hn hs => ?_⟩
  have h3 : rs / δ ≤ s := (h n hn).trans hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) h3
  have h4 : rs / s ≤ δ := by
    rw [div_le_iff₀ hs0]
    rw [div_le_iff₀ h₁] at h3
    linarith
  linarith [h₂ (rs / s) (by positivity) h4]

end TetrominoDeposition.Mix.Radii
