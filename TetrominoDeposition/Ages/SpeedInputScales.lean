/-
Le Chen. The exponents in the contradiction for the derivative of the speed. Book, Chapter 14.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Ages.SpeedInputProof

lemma ev_le (K : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ T : ℝ in atTop, K ≤ T^a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop K

/-- The length condition of the spatial lower bound. -/
lemma length_fits {α ε δ d₀ Z q T s n : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1/8)
    (hεδ : ε ≤ δ) (hδ : δ < 1/2) (hd₀ : 0 < d₀) (hZ : 0 < Z) (hq : 0 < q) (h3' : 3 ≤ T)
    (hsd : s = T^(2/ε)) (hn : n ≤ T^(1-3*ε/2)) (hd : (1+Z/q)^2/d₀ ≤ T) :
    n * (1 + Z * s^(1/2-δ) / q)^2 ≤ d₀ * (s/α) := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have up : ∀ {a b : ℝ}, a ≤ b → T^a ≤ T^b := fun h => Real.rpow_le_rpow_of_exponent_le hT1 h
  have mu : ∀ a b : ℝ, T^a * T^b = T^(a+b) := fun a b => (Real.rpow_add hT0 a b).symm
  have ps : ∀ a : ℝ, 0 < T^a := fun a => Real.rpow_pos_of_pos hT0 a
  have t1 : T^(1:ℝ) = T := Real.rpow_one T
  have h2e : (16:ℝ) ≤ 2/ε := by rw [le_div_iff₀ hε]; linarith
  have hs : 0 < s := hsd ▸ ps _
  have hTs : T ≤ s := by rw [hsd]; exact Real.self_le_rpow_of_one_le hT1 (by linarith)
  have hsα : s ≤ s/α := by rw [le_div_iff₀ hα]; nlinarith
  have a1 : 1 ≤ s^(1/2-δ) := Real.one_le_rpow (hT1.trans hTs) (by linarith)
  have a2 : 1 + Z * s^(1/2-δ) / q ≤ (1+Z/q) * s^(1/2-δ) := by
    have : (1+Z/q) * s^(1/2-δ) = s^(1/2-δ) + Z * s^(1/2-δ) / q := by ring
    linarith
  have a3 : n ≤ T := hn.trans ((up (by linarith : 1-3*ε/2 ≤ 1)).trans_eq t1)
  have a4 : (s^(1/2-δ))^2 * (T*T) ≤ s := by
    have b1 : T*T ≤ s^(2*δ) := by
      have : s^(2*δ) = T^(2/ε*(2*δ)) := hsd ▸ (Real.rpow_mul hT0.le _ _).symm
      rw [this]
      have b2 : (4:ℝ) ≤ 2/ε*(2*δ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
      calc T*T = T^(2:ℝ) := by rw [Real.rpow_two]; ring
        _ ≤ _ := up (by linarith)
    calc (s^(1/2-δ))^2 * (T*T) ≤ (s^(1/2-δ))^2 * s^(2*δ) := by gcongr
      _ = s := by
        rw [sq, ← Real.rpow_add hs, ← Real.rpow_add hs]
        convert Real.rpow_one s using 2; ring
  rw [div_le_iff₀ hd₀] at hd
  calc n * (1 + Z * s^(1/2-δ) / q)^2 ≤ T * ((1+Z/q) * s^(1/2-δ))^2 := by gcongr
    _ = (1+Z/q)^2 * (T * (s^(1/2-δ))^2) := by ring
    _ ≤ (T*d₀) * (T * (s^(1/2-δ))^2) := by gcongr
    _ = d₀ * ((s^(1/2-δ))^2 * (T*T)) := by ring
    _ ≤ d₀ * s := by gcongr
    _ ≤ d₀ * (s/α) := by gcongr

/-- The upper bound on the spatial difference is below its lower bound. -/
lemma bounds_clash {α ε δ c E Z q T s r n : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1/8) (hεδ : ε ≤ δ) (hc : 0 < c) (hE : 0 < E) (hZ : 0 < Z) (hq : 0 < q)
    (h3' : 3 ≤ T) (h3 : 3/α ≤ T) (hsd : s = T^(2/ε)) (hrd : r = T^(-((1-ε)/2))) (hn0 : 0 ≤ n)
    (hn : n ≤ T^(1-3*ε/2)) (hn' : T^(1-3*ε/2) < n + 1) (h4 : 4 ≤ T^(1-3*ε/2))
    (hf : 4*((2*Z+E)/q*(1+(2*Z+E)/q)*((2/ε+1)*(8/ε))^2)/c ≤ T^(ε/4)) :
    (2 * (Z * T^(1/2-δ)) + n * (E * r)) / q * (1 + (2 * (Z * T^(1/2-δ)) + n * (E * r)) / q) *
      Real.log (2+s/α)^2 < c * (n-1) := by
  set K₁ := (2*Z+E)/q with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set Kl := ((2/ε+1)*(8/ε))^2 with hKl
  have hKl0 : 0 < Kl := by positivity
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have up : ∀ {a b : ℝ}, a ≤ b → T^a ≤ T^b := fun h => Real.rpow_le_rpow_of_exponent_le hT1 h
  have mu : ∀ a b : ℝ, T^a * T^b = T^(a+b) := fun a b => (Real.rpow_add hT0 a b).symm
  have ps : ∀ a : ℝ, 0 < T^a := fun a => Real.rpow_pos_of_pos hT0 a
  have t1 : T^(1:ℝ) = T := Real.rpow_one T
  have h2e : (16:ℝ) ≤ 2/ε := by rw [le_div_iff₀ hε]; linarith
  have hs : 0 < s := hsd ▸ ps _
  have hr : 0 < r := hrd ▸ ps _
  have hTs : T ≤ s := by rw [hsd]; exact Real.self_le_rpow_of_one_le hT1 (by linarith)
  have hsα : s ≤ s/α := by rw [le_div_iff₀ hα]; nlinarith
  have hlogT : Real.log T ≤ T^(ε/8)/(ε/8) := Real.log_le_rpow_div hT0.le (by positivity)
  set J := (2 * (Z * T^(1/2-δ)) + n * (E * r)) / q with hJd
  set P := T^(1/2-ε) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hT1 (by linarith)
  have hJ0 : 0 ≤ J := by have := ps (1/2-δ); positivity
  have hJ : J ≤ K₁ * P := by
    have a1 : T^(1/2-δ) ≤ P := up (by linarith)
    have a2 : n * r ≤ P := by
      calc n * r ≤ T^(1-3*ε/2) * r := mul_le_mul_of_nonneg_right hn hr.le
        _ = P := by rw [hrd, mu]; congr 1; ring
    rw [hJd, hK₁, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hq.le
    nlinarith
  have hJJ : J * (1+J) ≤ K₁*(1+K₁) * P^2 := by
    calc J * (1+J) ≤ (K₁*P) * (P + K₁*P) := by gcongr
      _ = _ := by ring
  have hlog : Real.log (2+s/α)^2 ≤ Kl * T^(ε/4) := by
    have a1 : 2 + s/α ≤ T^(2/ε+1) := by
      rw [Real.rpow_add hT0, t1, ← hsd]
      have b1 : 1 ≤ s/α := (hT1.trans hTs).trans hsα
      calc 2 + s/α ≤ 3 * (s/α) := by linarith
        _ = s * (3/α) := by ring
        _ ≤ s * T := by gcongr
    have a2 := Real.log_le_log (by positivity) a1
    rw [Real.log_rpow hT0] at a2
    have a3 : 0 ≤ Real.log (2+s/α) :=
      Real.log_nonneg (by have : 0 < s/α := by positivity
                          linarith)
    calc Real.log (2+s/α)^2 ≤ ((2/ε+1) * (T^(ε/8)/(ε/8)))^2 := by
          refine pow_le_pow_left₀ a3 (a2.trans ?_) 2
          gcongr
      _ = Kl * (T^(ε/8) * T^(ε/8)) := by rw [hKl]; field_simp
      _ = Kl * T^(ε/4) := by rw [mu]; congr 2; ring
  have hP2 : P^2 = T^(1-2*ε) := by rw [sq, hP, mu]; congr 1; ring
  have hf' : K₁*(1+K₁)*Kl ≤ c/4 * T^(ε/4) := by
    rw [div_le_iff₀ hc] at hf; linarith
  calc J * (1+J) * Real.log (2+s/α)^2 ≤ (K₁*(1+K₁) * P^2) * (Kl * T^(ε/4)) := by gcongr
    _ = (K₁*(1+K₁)*Kl) * (T^(1-2*ε) * T^(ε/4)) := by rw [hP2]; ring
    _ ≤ (c/4 * T^(ε/4)) * (T^(1-2*ε) * T^(ε/4)) := by
      refine mul_le_mul_of_nonneg_right hf' (mul_pos (ps _) (ps _)).le
    _ = c/4 * T^(1-3*ε/2) := by
      rw [show c/4 * T^(ε/4) * (T^(1-2*ε) * T^(ε/4)) = c/4 * (T^(ε/4) * (T^(1-2*ε) * T^(ε/4))) by ring,
        mu, mu]
      congr 2; ring
    _ < c * (n-1) := by nlinarith

/-- With s = T^(2/ε), r = T^(-(1-ε)/2), m₀ = T^(-ε/4) and n the integer part of
T^(1-3ε/2), all size conditions hold for large T, and the upper bound on the
spatial difference is below its lower bound. -/
lemma scales {α ε δ c d₀ t₀ s₀ A E Z q κ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1/8) (hεδ : ε ≤ δ) (hδ : δ < 1/2) (hc : 0 < c) (hd₀ : 0 < d₀) (hE : 0 < E)
    (hZ : 0 < Z) (hq : 0 < q) (hκ : 0 < κ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      let s := T^(2/ε)
      let r := T^(-((1-ε)/2))
      let m := T^(-(ε/4))
      let n := ⌊T^(1-3*ε/2)⌋₊
      let J := (2 * (Z * T^(1/2-δ)) + n * (E * r)) / q
      T ≤ s ∧ s₀ ≤ T ∧ t₀ ≤ s/α ∧ r ≤ 1 ∧ 4 ≤ T * m ∧
      A * Real.sqrt (T * Real.log (2+T)) ≤ T * r * m ∧ r * Real.sqrt (2/m) + 3*r ≤ κ ∧
      2 ≤ n ∧ (n:ℝ) * (1 + Z * s^(1/2-δ) / q)^2 ≤ d₀ * (s/α) ∧
      J * (1+J) * Real.log (2+s/α)^2 < c * ((n:ℝ)-1) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (3/α)).and <| (eventually_ge_atTop s₀).and <|
      (eventually_ge_atTop t₀).and <| (ev_le (A^2*(8/ε)) (a := ε/4) (by positivity)).and <|
      (ev_le (5/κ) (a := 1/4) (by norm_num)).and <| (ev_le 4 (a := 1-3*ε/2) (by linarith)).and <|
      (eventually_ge_atTop ((1+Z/q)^2/d₀)).and <|
      (ev_le (4*((2*Z+E)/q*(1+(2*Z+E)/q)*((2/ε+1)*(8/ε))^2)/c) (a := ε/4) (by positivity)))
  refine ⟨max T₀ 1, le_max_right _ _, fun T hT => ?_⟩
  obtain ⟨h3, hs₀, ht₀, hA, hκ', h4, hd, hf⟩ := hT₀ T ((le_max_left _ _).trans hT)
  have h3' : 3 ≤ T := le_trans (by rw [le_div_iff₀ hα]; linarith) h3
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have up : ∀ {a b : ℝ}, a ≤ b → T^a ≤ T^b := fun h => Real.rpow_le_rpow_of_exponent_le hT1 h
  have mu : ∀ a b : ℝ, T^a * T^b = T^(a+b) := fun a b => (Real.rpow_add hT0 a b).symm
  have ps : ∀ a : ℝ, 0 < T^a := fun a => Real.rpow_pos_of_pos hT0 a
  have t1 : T^(1:ℝ) = T := Real.rpow_one T
  have e1 : ∀ a : ℝ, T * T^a = T^(1+a) := fun a => by rw [Real.rpow_add hT0, t1]
  have h2e : (16:ℝ) ≤ 2/ε := by rw [le_div_iff₀ hε]; linarith
  intro s r m n J
  have hs : 0 < s := ps _
  have hTs : T ≤ s := by rw [← t1]; exact up (by linarith)
  have hsα : s ≤ s/α := by rw [le_div_iff₀ hα]; nlinarith
  have hn : (n:ℝ) ≤ T^(1-3*ε/2) := Nat.floor_le (ps _).le
  have hn' : T^(1-3*ε/2) < n + 1 := Nat.lt_floor_add_one _
  have hTm : T * m = T^(1-ε/4) := by
    rw [e1]; congr 1
  refine ⟨hTs, hs₀, ht₀.trans (hTs.trans hsα), Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTm]; exact h4.trans (up (by linarith))
  · have e : T * r * m = T^(1/2+ε/4) := by
      rw [e1, mu]; congr 1; ring
    have hl : Real.log (2+T) ≤ (8/ε) * T^(ε/4) := by
      have h1 : Real.log (2+T) ≤ Real.log (T^2) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_pow] at h1
      have h2 : Real.log T ≤ T^(ε/4)/(ε/4) := Real.log_le_rpow_div hT0.le (by positivity)
      have h5 : (8/ε) * T^(ε/4) = 2 * (T^(ε/4)/(ε/4)) := by field_simp; ring
      push_cast at h1
      linarith
    rw [e]
    refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (ps _).le) |>.trans le_rfl
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hT0.le (Real.log_nonneg (by linarith)))]
    calc A^2 * (T * Real.log (2+T)) ≤ A^2 * (T * ((8/ε) * T^(ε/4))) := by gcongr
      _ = (A^2*(8/ε)) * (T * T^(ε/4)) := by ring
      _ ≤ T^(ε/4) * (T * T^(ε/4)) := by gcongr
      _ = (T^(1/2+ε/4))^2 := by
        rw [sq, e1, mu, mu]; congr 1; ring
  · have h1 : Real.sqrt (2/m) ≤ 2/m := by
      have hm1 : m ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)
      have : 1 ≤ 2/m := by rw [le_div_iff₀ (ps _)]; linarith
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h2 : r * (2/m) = 2 * T^(-(1/2-3*ε/4)) := by
      have : (m)⁻¹ = T^(ε/4) := by
        change (T^(-(ε/4)))⁻¹ = _
        rw [← Real.rpow_neg hT0.le, neg_neg]
      rw [div_eq_mul_inv, this, show r * (2 * T^(ε/4)) = 2 * (r * T^(ε/4)) by ring, mu]
      congr 2; ring
    have h5 : T^(-(1/2-3*ε/4)) ≤ T^(-(1/4:ℝ)) := up (by linarith)
    have h6 : r ≤ T^(-(1/4:ℝ)) := up (by linarith)
    have h7 : 5 * T^(-(1/4:ℝ)) ≤ κ := by
      rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, div_le_iff₀ (ps _)]
      rwa [div_le_iff₀' hκ] at hκ'
    have h8 : r * Real.sqrt (2/m) ≤ r * (2/m) := mul_le_mul_of_nonneg_left h1 (ps _).le
    linarith
  · exact Nat.le_floor (by push_cast; linarith)
  · exact length_fits hα hα1 hε hε1 hεδ hδ hd₀ hZ hq h3' rfl hn hd
  · exact bounds_clash hα hα1 hε hε1 hεδ hc hE hZ hq h3' h3 rfl rfl (Nat.cast_nonneg _) hn hn' h4 hf

end TetrominoDeposition.Ages.SpeedInputProof
