/-
Le Chen. Towards L:mix-a38: on the good event of the two bounds of
L:mix-a33 the path of the largest tilted score has a total displacement and a cost of the
order of m. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedCut
public import TetrominoDeposition.Mix.PathCostTarget
import TetrominoDeposition.Mix.PathShort
import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.TiltedVariance

open Ages Graphical Cell
open Ages (Diagram)
open PathMotion (runs gain gain_add physical_mono runs_score)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

lemma cost_gain (t : ℝ) (q : ℤ) : pathCost X t q = -gain X t q := by
  simp only [pathCost, gain]; ring

/-- The tilted score at the origin, less t g, is the value of a path that is best between its
ends. -/
lemma best_path {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {t : ℝ} (ht : 0 ≤ t)
    (w : ℝ) : ∃ (cs : List ℤ) (x k : ℤ), runs X ω 0 (0 + t) cs x 0 k ∧
      X.score 0 t w 0 ω - t * X.speed 0 = w * x + gain X t k ∧
      ∀ (l : List ℤ) (j : ℤ), runs X ω 0 (0 + t) l x 0 j → j ≤ k := by
  obtain ⟨x, k, hk, hq⟩ := X.score_winner hn hd 0 t w 0
  obtain ⟨cs, k', hr, hk', hmax⟩ := score_runs X hn le_rfl ht (x := x) (y := 0)
    (q := X.d * k - X.drift * t) ⟨k, hk, by ring⟩
  have e : k' = k := by
    have h₁ : X.d * ((k':ℝ) - k) = 0 := by linarith
    have h₂ := (mul_eq_zero.1 h₁).resolve_left X.d_pos.ne'
    exact_mod_cast sub_eq_zero.1 h₂
  subst e
  refine ⟨cs, x, k', hr, ?_, hmax⟩
  rw [hq, gain]
  push_cast
  ring

/-- Every path to the origin has a value of at most the tilted score. -/
lemma path_below {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {t : ℝ} (ht : 0 ≤ t)
    (w : ℝ) {l : List ℤ} {x j : ℤ} (h : runs X ω 0 (0 + t) l x 0 j) :
    w * x + gain X t j ≤ X.score 0 t w 0 ω - t * X.speed 0 := by
  obtain ⟨k, hk, k', hk', hq⟩ := runs_score X hn le_rfl ht h
  have h₁ : X.HasScore 0 t w x 0 ω (X.d * k' - X.drift * t + w * ((x:ℝ) - (0:ℤ))) :=
    ⟨k', hk', rfl⟩
  have h₂ := h₁.le_score hn hd
  have h₃ : X.d * (k:ℝ) = X.d * k' := by linarith
  have h₄ : X.d * (j:ℝ) ≤ X.d * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) X.d_pos.le
  rw [gain]
  push_cast at h₂
  linarith

/-- The two tails of the tilted score. -/
lemma score_between {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {r A P K V b M lam : ℝ}
    (hr : 0 ≤ r) (hA : 0 < A) (hM : 0 ≤ M) (hP : |lam| ≤ P)
    (h₁ : ω ∈ paysTilted X 0 r A 0 1 P K b M) (h₂ : ω ∈ reachesTilted X 0 r A P V b M 0) :
    -(V * (M + b) * A) ≤ X.score 0 (M * r) (lam / A) 0 ω - M * r * X.speed 0 ∧
      X.score 0 (M * r) (lam / A) 0 ω - M * r * X.speed 0 ≤ K * (M + b) * A := by
  have ht : 0 ≤ M * r := by positivity
  constructor
  · obtain ⟨cs, x, q, hq, h⟩ := h₂ lam hP
    refine le_trans ?_ (path_below hn hd ht (lam / A) hq)
    have h₃ := mul_le_mul_of_nonneg_right h hA.le
    have e : (lam * ((x:ℝ) - (0:ℤ)) / A ^ 2 - pathCost X (M * r) q / A) * A =
        lam / A * x + gain X (M * r) q := by
      rw [cost_gain]; push_cast; field_simp; ring
    rw [e] at h₃
    linarith
  · obtain ⟨cs, x, k, hk, e, -⟩ := best_path hn hd ht (lam / A)
    have h := (h₁ cs x 0 k hk (by simp; positivity) lam hP).1
    have h₃ := mul_le_mul_of_nonneg_right h hA.le
    have e' : (lam * ((x:ℝ) - (0:ℤ)) / A ^ 2 - pathCost X (M * r) k / A) * A =
        lam / A * x + gain X (M * r) k := by
      rw [cost_gain]; push_cast; field_simp; ring
    rw [e'] at h₃
    rw [e]
    have h₄ : 0 ≤ |(x:ℝ) - (0:ℤ)| / A ^ 2 * A := by positivity
    linarith

/-- The path of the tilted score on the good event with the error b = m. -/
theorem good_path {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {r A P K V lam : ℝ}
    {m : ℕ} (hr : 0 ≤ r) (hA : 0 < A) (hP : |lam| ≤ P)
    (h₁ : ω ∈ paysTilted X 0 r A 0 1 P K m m) (h₂ : ω ∈ reachesTilted X 0 r A P V m m 0) :
    ∃ s k : ℕ → ℤ, s m = 0 ∧ Parts X ω 0 r m s k ∧
      (∀ (l : List ℤ) (j : ℤ), runs X ω 0 (0 + m * r) l (s 0) (s m) j →
        j ≤ ∑ i ∈ Finset.range m, k i) ∧
      X.score 0 (m * r) (lam / A) 0 ω - m * r * X.speed 0 =
        lam / A * ((s 0 : ℝ) - s m) + gain X (m * r) (∑ i ∈ Finset.range m, k i) ∧
      (∀ i j, i ≤ m → j ≤ m → |(s j : ℝ) - s i| ≤ 2 * (K + V) * m * A ^ 2) ∧
      -gain X (m * r) (∑ i ∈ Finset.range m, k i) ≤ 2 * (P * (K + V) + V) * m * A := by
  have ht : 0 ≤ (m:ℝ) * r := by positivity
  have hP₀ := (abs_nonneg lam).trans hP
  obtain ⟨cs, x, q, hq, e, hmax⟩ := best_path hn hd ht (lam / A)
  obtain ⟨s, k, h₀, hsm, hk, hp, hcut⟩ := parts_exist X hr m hq
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ i ∈ Finset.range m, |(s (i+1) : ℝ) - s i| := ⟨_, rfl⟩
  have hlow := (score_between hn hd hr hA (Nat.cast_nonneg m) hP h₁ h₂).1
  have hpay := (h₁ cs x 0 q hq (by simp; positivity) lam hP).2 m rfl (fun _ => false)
    (fun i => s (m - i)) fun i hi => by
      obtain ⟨l, l', a, b, hl, hl', hw, hab⟩ := hcut (m - i) (Nat.sub_le _ _)
      have e₁ : 0 + (m:ℝ) * r - i * r = 0 + ((m - i : ℕ):ℝ) * r := by
        rw [Nat.cast_sub hi]; ring
      change modOrdCut _ _ _ _ cs x 0 q (X.physical (0 + (m:ℝ) * r - i * r)) _
      rw [e₁]
      exact ⟨l, l', b, a, hl, hl', hw, hab⟩
  have hsum : ∑ i ∈ Finset.range m, |(s (m - (i+1)) : ℝ) - s (m - i)| = D := by
    rw [hD, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show m - 1 - i + 1 = m - i by omega, show m - 1 - i = m - (i+1) by omega,
      show m - (m - (i+1)) = i + 1 by omega, show m - (m - i) = i by omega, abs_sub_comm]
  rw [hsum] at hpay
  have h₃ := mul_le_mul_of_nonneg_right hpay hA.le
  have e' : (lam * ((x:ℝ) - (0:ℤ)) / A ^ 2 - pathCost X (m * r) q / A) * A =
      lam / A * x + gain X (m * r) q := by
    rw [cost_gain]; push_cast; field_simp; ring
  rw [e', ← e] at h₃
  have hDA : D / A * A = D := by field_simp
  have h₄ : D / A ^ 2 * A = D / A := by field_simp
  have h₅ : D / A ≤ 2 * (K + V) * m * A := by
    have : (K * ((m:ℝ) + m) - D / A ^ 2) * A = K * (m + m) * A - D / A := by rw [sub_mul, h₄]
    rw [this] at h₃
    linarith
  have h₆ : D ≤ 2 * (K + V) * m * A ^ 2 := by
    rw [div_le_iff₀ hA] at h₅
    linarith
  have hd' : ∀ i j, i ≤ j → j ≤ m → |(s j : ℝ) - s i| ≤ D := by
    intro i j hij hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [← move_block s i n, hD, Shells.Tilted.block]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₇ : ∑ a ∈ Finset.range (i+n), |(s (a+1) : ℝ) - s a| ≤
        ∑ a ∈ Finset.range m, |(s (a+1) : ℝ) - s a| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hj)
        fun _ _ _ => abs_nonneg _
    rw [Finset.sum_range_add] at h₇
    have h₈ : 0 ≤ ∑ a ∈ Finset.range i, |(s (a+1) : ℝ) - s a| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  subst h₀
  refine ⟨s, k, hsm, hp, ?_, ?_, ?_, ?_⟩
  · intro l j hl
    rw [hk]
    rw [hsm] at hl
    exact hmax l j hl
  · rw [hsm, hk, e]; push_cast; ring
  · intro i j hi hj
    rcases le_total i j with h | h
    · exact (hd' i j h hj).trans h₆
    · rw [abs_sub_comm]
      exact (hd' j i h hi).trans h₆
  · rw [hk]
    have h₇ : |(s 0 : ℝ)| ≤ D := by
      have := hd' 0 m (Nat.zero_le _) le_rfl
      rwa [hsm, Int.cast_zero, zero_sub, abs_neg] at this
    have h₈ : lam / A * s 0 ≤ P * (2 * (K + V) * m * A) := by
      calc lam / A * s 0 ≤ |lam / A * s 0| := le_abs_self _
        _ = |lam| * (|(s 0 : ℝ)| / A) := by rw [abs_mul, abs_div, abs_of_pos hA]; ring
        _ ≤ P * (D / A) := mul_le_mul hP (div_le_div_of_nonneg_right h₇ hA.le) (by positivity) hP₀
        _ ≤ _ := mul_le_mul_of_nonneg_left h₅ hP₀
    linarith

end TetrominoDeposition.Mix.TiltedVariance
