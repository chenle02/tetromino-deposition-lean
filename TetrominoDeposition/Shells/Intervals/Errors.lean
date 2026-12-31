/-
Le Chen. The errors of the cost comparison on short pieces. Book, Chapter 16: the growth
of B absorbs the logarithms, uniformly over the length of the piece.
-/
module

public import TetrominoDeposition.Shells.Interior.SlabCost
public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Intervals

open Variables (Scales)
open Interior (allowance)

lemma log_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (2 + x*y) ≤ Real.log (2+x) + Real.log (2+y) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by nlinarith)

lemma log_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (2+x) :=
  Real.log_nonneg (by linarith)

/-- A power of a logarithm is below every power of the ratio. -/
lemma log_power {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (k : ℕ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log (2 + c*x))^k ≤ E * x^a := by
  let r := a/(k+1)
  have hr : 0 < r := by positivity
  let e := 1 + (2+c)^r/r
  have he : 1 ≤ e := le_add_of_nonneg_right (by positivity)
  refine ⟨e^k, one_le_pow₀ he, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x^r := Real.one_le_rpow hx hr.le
  have h : 1 + Real.log (2 + c*x) ≤ e * x^r := by
    have h2 := Real.log_le_rpow_div (show 0 ≤ 2 + c*x by positivity) hr
    have h3 : (2 + c*x)^r ≤ (2+c)^r * x^r := by
      rw [← Real.mul_rpow (by positivity) hx0.le]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) hr.le
    have h4 : (2 + c*x)^r/r ≤ (2+c)^r/r * x^r := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h3 hr.le
    calc _ ≤ x^r + (2+c)^r/r * x^r := add_le_add h1 (h2.trans h4)
      _ = _ := by simp only [e]; ring
  have h0 : 0 ≤ 1 + Real.log (2 + c*x) := by
    have := log_nonneg (show 0 ≤ c*x by positivity)
    linarith
  calc _ ≤ (e * x^r)^k := pow_le_pow_left₀ h0 h k
    _ = e^k * x^(r*k) := by rw [mul_pow, Real.rpow_mul_natCast hx0.le]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by positivity)
      simp only [r]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith

variable {S : Scales} {v : ℝ → ℝ}

/-- The supremum of e^{-ax}(1+x)^k in the book, at every length h ≤ l. -/
lemma budget (s : S.Physical v) (k : ℕ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ h l : ℝ, S.t₀ ≤ l → h ≤ l →
      S.errB h * (1 + Real.log (2 + l / max 1 h))^k ≤ E * S.B l := by
  obtain ⟨E, hE, h⟩ := log_power s.a_pos s.t₀_pos.le k
  refine ⟨E*S.R, one_le_mul_of_one_le_of_one_le hE s.R_ge, fun d l hl hd => ?_⟩
  let m := max S.t₀ d
  have hm : S.t₀ ≤ m := le_max_left _ _
  have hm0 : 0 < m := s.t₀_pos.trans_le hm
  have hml : m ≤ l := max_le hl hd
  have h1 : 0 < max 1 d := lt_max_of_lt_left one_pos
  have hx : 1 ≤ l/m := (one_le_div hm0).mpr hml
  have hmd : m ≤ S.t₀ * max 1 d :=
    max_le (le_mul_of_one_le_right s.t₀_pos.le (le_max_left _ _))
      ((le_max_right _ _).trans (le_mul_of_one_le_left h1.le s.t₀_ge))
  have h2 : l / max 1 d ≤ S.t₀ * (l/m) := by
    rw [← mul_div_assoc, div_le_div_iff₀ h1 hm0]
    nlinarith [hm0.le.trans hml]
  have h3 : 0 ≤ l / max 1 d := div_nonneg (hm0.le.trans hml) h1.le
  have h4 : (1 + Real.log (2 + l / max 1 d))^k ≤ E * (l/m)^S.a :=
    (pow_le_pow_left₀ (by linarith [log_nonneg h3])
      (add_le_add le_rfl (Real.log_le_log (by linarith) (by linarith))) k).trans (h _ hx)
  have hb : 0 < S.B m := s.pos m hm0
  calc S.errB d * _ ≤ S.B m * (E * (l/m)^S.a) := mul_le_mul_of_nonneg_left h4 hb.le
    _ = E * ((l/m)^S.a * S.B m) := by ring
    _ ≤ E * (S.R * S.B l) :=
      mul_le_mul_of_nonneg_left (s.lowerRatio hm hml) (by linarith)
    _ = _ := by ring

/-- The size of a problem: tail parameter, ratio of times and start radius. -/
def size (T D u s : ℝ) : ℝ := u + Real.log (2 + T/s) + Real.log (2 + D)

section size

variable {T D u l d V : ℝ} {k : ℕ} {i j : ℤ} {y : ℝ}

lemma size_one {t : ℝ} (hu : 1 ≤ u) (hT : 0 ≤ T) (ht : 0 < t) (hD : 0 ≤ D) :
    1 ≤ size T D u t := by
  have := log_nonneg (div_nonneg hT ht.le)
  have := log_nonneg hD
  unfold size
  linarith

/-- On a piece of length d ≤ l with an endpoint in the enlarged window, the
allowance is at most the size, up to one logarithm of l/d. -/
lemma allowance_le (s : S.Physical v) {t : ℝ} (hu : 1 ≤ u) (ht : S.t₀ ≤ t) (htl : t ≤ l)
    (hlT : l ≤ T) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (near : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ (D + V * size T D u t ^ k) * S.W T) :
    0 ≤ allowance S T y u d i j ∧
    allowance S T y u d i j ≤ (1 + Real.log (1+V) + k) * size T D u t *
      (1 + Real.log (2 + l / max 1 d)) := by
  have ht0 := s.t₀_pos.trans_le ht
  have hl0 := ht0.trans_le htl
  have hT0 := hl0.trans_le hlT
  have hW : S.errW T = S.W T := by
    simp only [Scales.errW, max_eq_right (ht.trans (htl.trans hlT))]
  have hWp := s.W_pos hT0
  have h1 : 0 < max 1 d := lt_max_of_lt_left one_pos
  have hL := size_one hu hT0.le ht0 hD
  set L := size T D u t with hLd
  have hr : 0 ≤ min |(i:ℝ)-y| |(j:ℝ)-y| / S.W T := by positivity
  have hx : 0 ≤ l / max 1 d := by positivity
  have hp : 1 ≤ L^k := one_le_pow₀ hL
  have e1 : Real.log (2 + T / max 1 d) ≤ Real.log (2 + T/t) + Real.log (2 + l / max 1 d) := by
    have e : T / max 1 d = T/l * (l / max 1 d) := by field_simp
    rw [e]
    refine (log_mul (by positivity) hx).trans (add_le_add_left (Real.log_le_log (by positivity) ?_) _)
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hT0.le ht0 htl)
  have e2 : Real.log (2 + min |(i:ℝ)-y| |(j:ℝ)-y| / S.W T) ≤
      Real.log (2+D) + (Real.log (1+V) + k) * L := by
    have h2 : 2 + min |(i:ℝ)-y| |(j:ℝ)-y| / S.W T ≤ (2+D) * ((1+V) * L^k) := by
      have := (div_le_iff₀ hWp).mpr near
      nlinarith [mul_nonneg hV (zero_le_one.trans hp), mul_nonneg hD (mul_nonneg hV (zero_le_one.trans hp)),
        mul_le_mul_of_nonneg_left hp (show 0 ≤ 2+D by linarith)]
    refine (Real.log_le_log (by positivity) h2).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h3 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h4 : 0 ≤ Real.log (1+V) := Real.log_nonneg (by linarith)
    have h5 : (k:ℝ) * Real.log L ≤ k * L := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have h6 := log_nonneg hx
  have h7 : 0 ≤ Real.log (1+V) := Real.log_nonneg (by linarith)
  unfold allowance
  rw [hW]
  refine ⟨by linarith [log_nonneg hr, log_nonneg (show 0 ≤ T / max 1 d by positivity)], ?_⟩
  have h8 : u + Real.log (2 + T/t) + Real.log (2+D) = L := rfl
  have h9 : 0 ≤ (Real.log (1+V) + k) * L := by positivity
  nlinarith [mul_nonneg h9 h6, mul_le_mul_of_nonneg_right hL h6]

end size

end TetrominoDeposition.Shells.Intervals
