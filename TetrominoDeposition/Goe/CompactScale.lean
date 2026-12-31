/-
Le Chen. T:goe-flat, L:goe-compact, step 2, the scale: cube roots, the joins from the upper cost
comparison, and the least cost paths from the intervals of ordinary paths. No probability. Book,
Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CompactPath
import TetrominoDeposition.Shells.Variables.PathMatch

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Shells.Variables

/-- The cube root. -/
def root (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

lemma root_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg h _
lemma root_pos {x : ℝ} (h : 0 < x) : 0 < root x := Real.rpow_pos_of_pos h _
lemma root_mono {x y : ℝ} (h : 0 ≤ x) (hxy : x ≤ y) : root x ≤ root y :=
  Real.rpow_le_rpow h hxy (by norm_num)
lemma root_mul {x y : ℝ} (h : 0 ≤ x) (hy : 0 ≤ y) : root (x * y) = root x * root y :=
  Real.mul_rpow h hy
lemma root_cube {x : ℝ} (h : 0 ≤ x) : root x ^ 3 = x := by
  rw [root, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
lemma cube_root {x : ℝ} (h : 0 ≤ x) : root (x ^ 3) = x := by
  rw [root, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
lemma root_sq {x : ℝ} (h : 0 ≤ x) : x ^ (2 / 3 : ℝ) = root x ^ 2 := by
  rw [root, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
lemma root_eight {x : ℝ} (h : 0 ≤ x) : root (8 * x) = 2 * root x := by
  rw [root_mul (by norm_num) h, show (8 : ℝ) = 2 ^ 3 by norm_num, cube_root (by norm_num)]

/-- B(t) is of order t^(1/3). -/
lemma scale_root {B : ℝ → ℝ} (hB : ∀ t, 0 < t → 0 < B t)
    (h : ∃ l L : ℝ, 0 < l ∧ ∀ᶠ t : ℝ in atTop, l * t ≤ B t ^ 3 ∧ B t ^ 3 ≤ L * t) :
    ∃ b₁ b₂ t₁ : ℝ, 0 < b₁ ∧ 1 ≤ b₂ ∧ ∀ t, t₁ ≤ t → b₁ * root t ≤ B t ∧ B t ≤ b₂ * root t := by
  obtain ⟨l, L, hl, h⟩ := h
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  refine ⟨root l, max 1 (root (max L 0)), max T 1, root_pos hl, le_max_left _ _, fun t ht => ?_⟩
  have h0 : 0 < t := one_pos.trans_le ((le_max_right _ _).trans ht)
  obtain ⟨h1, h2⟩ := hT t ((le_max_left _ _).trans ht)
  have hb := (hB t h0).le
  constructor
  · rw [← root_mul hl.le h0.le, ← cube_root hb]
    exact root_mono (by positivity) h1
  · have h3 : B t ^ 3 ≤ max L 0 * t :=
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
    calc B t = root (B t ^ 3) := (cube_root hb).symm
      _ ≤ root (max L 0 * t) := root_mono (by positivity) h3
      _ = root (max L 0) * root t := root_mul (le_max_right _ _) h0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (root_nonneg h0.le)

variable {X : AxisZ} {S : Scales} {c : ℝ}

/-- The upper half of P:tt-cost gives the joins. -/
lemma joins_of {F : Shape} {C K T u a L Z b₁ b₂ R r : ℝ} {k : ℕ} {hi : ℝ}
    (hcost : Interior.CostComparison S c F (1 / 8) C k (-hi) T ((0 : ℤ) : ℝ) u X)
    (hpos : ∀ t, 0 < t → 0 < S.B t) (hu : 1 ≤ u)
    (hFC : 1 ≤ F.C) (hC : 1 ≤ C) (hb₁ : 0 < b₁)
    (hB : ∀ t, a ≤ t → b₁ * root t ≤ S.B t ∧ S.B t ≤ b₂ * root t)
    (hpoly : ∀ t, a ≤ t → ∀ x, |x| ≤ F.q * t →
      F.Φ t x ≤ F.C * S.B t * (1 + |x| / S.W t) ^ F.m)
    (ha1 : 1 ≤ a) (ha0 : S.t₀ ≤ a) (haT : S.t₀ ≤ T) (hT : 0 < T)
    (hL : u + Real.log (2 + T / a) + Real.log (2 + K) ≤ L) (hR : R ≤ K * S.W T)
    (hsize : C * L ^ k ≤ a) (hZ : 0 ≤ Z) (hr : r ≤ Z * root a ^ 2)
    (hcone : Z * root a ^ 2 ≤ F.q * a) (hq : 0 ≤ F.q) :
    Joins X c (hi - T) hi a r R
      (root a * (9 / 8 * F.C * (2 * b₂) * (1 + Z / b₁ ^ 2) ^ F.m + C * (2 * b₂) * L ^ k)) := by
  intro s t i j h1 h2 h3 h4 h5 h6
  have a0 : 0 < a := one_pos.trans_le ha1
  have hh : 0 < t - s := a0.trans_le h3
  obtain ⟨-, hc⟩ := hcost (before (-t)) (before (-s)) (.inl rfl) (.inl rfl)
    (by rw [time_before]; linarith) (by rw [time_before]; linarith)
    (by rw [time_before, time_before]; linarith) j i
  rw [time_before, time_before, show -s - -t = t - s by ring] at hc
  set h := t - s with hdef
  have ra := root_pos a0
  have rh : root h ≤ 2 * root a := by
    rw [← root_eight a0.le]; exact root_mono hh.le (by linarith)
  have rh' : root a ≤ root h := root_mono a0.le h3
  have b2 : 0 ≤ b₂ := by
    by_contra hn
    have h1 := (hB h h3).2
    have h2 := hpos h hh
    have := mul_nonneg (neg_nonneg.2 (not_le.1 hn).le) (root_nonneg hh.le)
    linarith
  have Bh : S.B h ≤ 2 * b₂ * root a := by
    have := mul_le_mul_of_nonneg_left rh b2
    linarith [(hB h h3).2]
  have Wh : b₁ ^ 2 * root a ^ 2 ≤ S.W h := by
    rw [Scales.W, width, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left rh' hb₁.le).trans (hB h h3).1) 2
  have WT : 0 < S.W T := by rw [Scales.W, width]; have := hpos T hT; positivity
  have eT : S.errW T = S.W T := by rw [Scales.errW, max_eq_right haT]
  have eB : S.errB h = S.B h := by rw [Scales.errB, max_eq_right (ha0.trans h3)]
  have hz : |(i : ℝ) - j| ≤ Z * root a ^ 2 := h5.trans hr
  have hal : Interior.allowance S T ((0 : ℤ) : ℝ) u h j i ≤ L := by
    refine le_trans ?_ hL
    unfold Interior.allowance
    have m1 : T / max 1 h ≤ T / a :=
      div_le_div_of_nonneg_left hT.le a0 (h3.trans (le_max_right _ _))
    have m2 : min |(j : ℝ) - (0 : ℤ)| |(i : ℝ) - (0 : ℤ)| / S.errW T ≤ K := by
      rw [eT, div_le_iff₀ WT]
      simp only [Int.cast_zero, sub_zero]
      rcases h6 with h6 | h6
      · exact (min_le_right _ _).trans (h6.trans hR)
      · exact (min_le_left _ _).trans (h6.trans hR)
    have m0 : 0 ≤ min |(j : ℝ) - (0 : ℤ)| |(i : ℝ) - (0 : ℤ)| / S.errW T := by
      rw [eT]; positivity
    have m3 : 0 ≤ T / max 1 h := by positivity
    have := Real.log_le_log (by linarith) (add_le_add_right m1 2)
    have := Real.log_le_log (by linarith) (add_le_add_right m2 2)
    linarith
  have hal0 : 0 ≤ Interior.allowance S T ((0 : ℤ) : ℝ) u h j i := by
    unfold Interior.allowance
    have := Real.log_nonneg (show 1 ≤ 2 + T / max 1 h by
      have : 0 ≤ T / max 1 h := by positivity
      linarith)
    have := Real.log_nonneg (show 1 ≤ 2 + min |(j : ℝ) - (0 : ℤ)| |(i : ℝ) - (0 : ℤ)| / S.errW T by
      have : 0 ≤ min |(j : ℝ) - (0 : ℤ)| |(i : ℝ) - (0 : ℤ)| / S.errW T := by
        rw [eT]; positivity
      linarith)
    linarith
  have hAk := pow_le_pow_left₀ hal0 hal k
  have hzq : |(i : ℝ) - j| ≤ F.q * h := (hz.trans hcone).trans (mul_le_mul_of_nonneg_left h3 hq)
  obtain ⟨p, hp, hpc⟩ := hc hzq
    ((mul_le_mul_of_nonneg_left hAk (by linarith)).trans (hsize.trans h3))
  refine ⟨p, hp, hpc.trans ?_⟩
  have hph := hpoly h h3 _ hzq
  have q1 : |(i : ℝ) - j| / S.W h ≤ Z / b₁ ^ 2 := by
    rw [div_le_div_iff₀ (by have := hpos h hh; rw [Scales.W, width]; positivity) (by positivity)]
    calc |(i : ℝ) - j| * b₁ ^ 2 ≤ Z * root a ^ 2 * b₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hz (by positivity)
      _ = Z * (b₁ ^ 2 * root a ^ 2) := by ring
      _ ≤ Z * S.W h := mul_le_mul_of_nonneg_left Wh hZ
  have q0 : 0 ≤ |(i : ℝ) - j| / S.W h := by rw [Scales.W, width]; positivity
  have q2 : (1 + |(i : ℝ) - j| / S.W h) ^ F.m ≤ (1 + Z / b₁ ^ 2) ^ F.m :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have q3 : F.Φ h ((i : ℝ) - j) ≤ F.C * (2 * b₂ * root a) * (1 + Z / b₁ ^ 2) ^ F.m := by
    refine hph.trans (mul_le_mul (mul_le_mul_of_nonneg_left Bh (by linarith)) q2 (by positivity) ?_)
    positivity
  have q4 : C * S.errB h * Interior.allowance S T ((0 : ℤ) : ℝ) u h j i ^ k ≤
      C * (2 * b₂ * root a) * L ^ k := by
    rw [eB]
    exact mul_le_mul (mul_le_mul_of_nonneg_left Bh (by linarith)) hAk (by positivity)
      (by positivity)
  calc _ ≤ (1 + 1 / 8) * (F.C * (2 * b₂ * root a) * (1 + Z / b₁ ^ 2) ^ F.m) +
        C * (2 * b₂ * root a) * L ^ k := by
          exact add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num)) q4
    _ = _ := by ring

/-- L:tt-ordinary gives the least cost path between two prescribed ends, its cost, and the
costs and ranges of all its pieces of length at least a. -/
lemma optimal_of {K C T u a s t hi : ℝ} {k m : ℕ} {i j : ℤ}
    (h : Controlled S c K C k m (-hi) T 0 u X) (hK : 1 ≤ K) (ha : S.t₀ ≤ a)
    (hsize : C * (u + Real.log (2 + T / a) + Real.log (2 + K)) ^ m ≤ a)
    (h1 : hi - T ≤ s) (h2 : t ≤ hi) (h3 : a ≤ t - s) (hB : 0 ≤ S.B a)
    (hj : |(j : ℝ)| ≤ K * S.W T) (hij : |(i : ℝ) - j| ≤ K * S.W (t - s)) :
    ∃ p, Optimal X c s t i j p ∧
      |p.cost c| ≤ C * (u + Real.log (2 + T / a) + Real.log (2 + K)) ^ k * S.B (t - s) ∧
      Diameter.RangeCost S c a (C * (u + Real.log (2 + T / a) + Real.log (2 + K)) ^ k) p := by
  have key := h K a hK ha hsize (before (-t)) (before (-s)) (.inl rfl) (.inl rfl)
    (by rw [time_before]; linarith) (by rw [time_before]; linarith)
    (by rw [time_before, time_before]; linarith) j (by simpa using hj)
  rw [time_before, time_before, show -s - -t = t - s by ring] at key
  obtain ⟨-, h4, h5⟩ := key
  obtain ⟨m', hm, hb⟩ := h4 i hij
  rcases hm with ⟨-, hm⟩ | ⟨p, hp, hm, hle⟩
  · exact absurd hm (WithTop.coe_ne_top)
  · have e : m' = p.cost c := WithTop.coe_injective hm
    refine ⟨p, ⟨hp, hle⟩, e ▸ hb, h5 p hp.2.1 ⟨hp.1, .inr ⟨?_, ?_⟩⟩⟩
    · rw [hp.2.1, hp.2.2]; exact hij
    · intro q hq
      rw [hp.2.1, hp.2.2] at hq
      have := hle q hq
      have : 0 ≤ K * S.B a := by positivity
      linarith

end TetrominoDeposition.Goe
