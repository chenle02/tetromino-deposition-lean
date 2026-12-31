/-
Le Chen. Towards L:mix-grid: the choice of a dyadic subdivision for a
given velocity, the bins, and the two deterministic bounds on the cost of a chain of joins.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedTarget
public import TetrominoDeposition.Mix.PowerRatioTarget
public import TetrominoDeposition.Mix.PathCostTarget
public import TetrominoDeposition.Mix.JoinsTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.GridCost

open Ages (Diagram)
open Shells.Dual (phi values)

/-- The first subdivision from k₀ on whose velocity reaches v. -/
lemma pick {R h v : ℝ} {a : ℕ → ℝ} {k₀ K : ℕ} (hh : 0 < h)
    (ha : ∀ k ≤ K, 0 < a k) (hs : ∀ k, k + 1 ≤ K → a (k+1) ≤ R * a k) (hk : k₀ ≤ K)
    (ht : v ≤ 2 ^ K * a K ^ 2 / h) :
    ∃ k, k₀ ≤ k ∧ k ≤ K ∧ v ≤ 2 ^ k * a k ^ 2 / h ∧
      (k = k₀ ∨ (0 < v ∧ 2 ^ k * a k ^ 2 / h ≤ 2 * R ^ 2 * v)) := by
  classical
  have hex : ∃ i, v ≤ 2 ^ (k₀ + i) * a (k₀ + i) ^ 2 / h := ⟨K - k₀, by
    rw [Nat.add_sub_cancel' hk]; exact ht⟩
  have hf := Nat.find_spec hex
  have hle : Nat.find hex ≤ K - k₀ := Nat.find_min' hex (by rw [Nat.add_sub_cancel' hk]; exact ht)
  refine ⟨k₀ + Nat.find hex, Nat.le_add_right _ _, by omega, hf, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h₀ | h₀
  · left; rw [h₀, add_zero]
  right
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hn := Nat.find_min hex (m := i) (by omega)
  rw [not_le] at hn
  rw [hi] at hle ⊢
  have ha₀ := ha (k₀ + i) (by omega)
  have ha₁ := ha (k₀ + (i + 1)) (by omega)
  have hs₁ := hs (k₀ + i) (by omega)
  have hv₀ : 0 < v := lt_of_le_of_lt (by positivity) hn
  refine ⟨hv₀, ?_⟩
  have h₁ : a (k₀ + (i + 1)) ^ 2 ≤ (R * a (k₀ + i)) ^ 2 := pow_le_pow_left₀ ha₁.le hs₁ 2
  calc 2 ^ (k₀ + (i+1)) * a (k₀ + (i+1)) ^ 2 / h
      ≤ 2 ^ (k₀ + (i+1)) * (R * a (k₀ + i)) ^ 2 / h := by gcongr
    _ = 2 * R ^ 2 * (2 ^ (k₀ + i) * a (k₀ + i) ^ 2 / h) := by ring
    _ ≤ 2 * R ^ 2 * v := by gcongr

/-- A bin of width w that contains x in its middle half. -/
lemma near_bin {w x z : ℝ} {G : ℕ} (hw : 0 < w) (h : |x - z| ≤ G * w) :
    ∃ a ∈ Finset.Icc (-(G:ℤ)) G, |x - (z + a * w)| ≤ w / 2 := by
  have h₁ := abs_sub_round ((x - z) / w)
  have h₂ : |(x - z) / w| ≤ G := by rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]; exact h
  have h₃ := abs_le.1 h₁
  have h₄ := abs_le.1 h₂
  refine ⟨round ((x - z) / w), Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have : (-(G:ℝ)) - 1 < round ((x - z) / w) := by linarith
    have : -(G:ℤ) - 1 < round ((x - z) / w) := by exact_mod_cast this
    omega
  · have : (round ((x - z) / w) : ℝ) < G + 1 := by linarith
    have : round ((x - z) / w) < (G:ℤ) + 1 := by exact_mod_cast this
    omega
  · have e : x - (z + round ((x - z) / w) * w) = ((x - z) / w - round ((x - z) / w)) * w := by
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hw]
    linarith [mul_le_mul_of_nonneg_right h₁ hw.le]

lemma card_bins (G : ℕ) : ((Finset.Icc (-(G:ℤ)) G).card : ℝ) = 2 * G + 1 := by
  have : (Finset.Icc (-(G:ℤ)) G).card = 2 * G + 1 := by rw [Int.card_Icc]; omega
  rw [this]; push_cast; ring

lemma one_le_log {m : ℕ} (hm : 3 ≤ m) : 1 ≤ Real.log m := by
  have h : (3:ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma Connects.weaken {S : Type*} [MeasurableSpace S] {X : Diagram S} {e f K K' : ℝ} {x y : ℤ}
    {ω : S} (h : Connects X e f x y K ω) (hK : K ≤ K') : Connects X e f x y K' ω := by
  intro w h₁ h₂
  obtain ⟨q, V, h₃, h₄⟩ := h w h₁ h₂
  exact ⟨q, V, h₃, h₄.trans hK⟩

/-- What the proof uses of E:mix-43, from the first age on. -/
def Ratios (sp : ℝ → ℝ → Prop) (a b R t₀ : ℝ) : Prop :=
  ∀ r t A B : ℝ, t₀ ≤ r → r ≤ t → sp r A → sp t B →
    (t / r) ^ a / R ≤ B / A ∧ B / A ≤ R * (t / r) ^ b ∧ B / A ≤ Real.sqrt (t / r)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {a b R t₀ : ℝ}

lemma scale_le (hW : Ratios (IsScale X) a b R t₀) (ha : 0 < a) (hR : 1 ≤ R) (ht₀ : 1 ≤ t₀)
    {r t A B : ℝ} (hr : t₀ ≤ r) (hrt : r ≤ t) (hA : IsScale X r A) (hB : IsScale X t B) :
    A ≤ R * B := by
  have hA₀ : 0 < A := by linarith [hA.1]
  have hr₀ : 0 < r := by linarith
  have h := (hW r t A B hr hrt hA hB).1
  have h₁ : 1 ≤ (t / r) ^ a := Real.one_le_rpow ((one_le_div hr₀).2 hrt) ha.le
  have h₂ : 1 / R ≤ B / A := (div_le_div_of_nonneg_right h₁ (by linarith)).trans h
  rw [div_le_div_iff₀ (by linarith) hA₀] at h₂
  linarith

lemma scale_sq (hW : Ratios (IsScale X) a b R t₀) (ht₀ : 1 ≤ t₀) {r t A B : ℝ} (hr : t₀ ≤ r)
    (hrt : r ≤ t) (hA : IsScale X r A) (hB : IsScale X t B) : B ^ 2 ≤ t / r * A ^ 2 := by
  have hA₀ : 0 < A := by linarith [hA.1]
  have hB₀ : 0 < B := by linarith [hB.1]
  have hr₀ : 0 < r := by linarith
  have h := (hW r t A B hr hrt hA hB).2.2
  have h₁ := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sq_sqrt (div_nonneg (hr₀.le.trans hrt) hr₀.le), div_pow, div_le_iff₀ (by positivity)]
    at h₁
  exact h₁

/-- The width of the window in bins of the length h / 2^k. -/
lemma window_bins (hW : Ratios (IsScale X) a b R t₀) (ha : 0 < a) (hR : 1 ≤ R) (ht₀ : 1 ≤ t₀)
    {r h A D : ℝ} {k : ℕ} (hr : t₀ ≤ r) (hrh : r ≤ h) (hl : t₀ ≤ h / 2 ^ k)
    (hA : IsScale X r A) (hD : IsScale X (h / 2 ^ k) D) : A ^ 2 ≤ R ^ 2 * 2 ^ k * D ^ 2 := by
  have hA₀ : 0 < A := by linarith [hA.1]
  have hD₀ : 0 < D := by linarith [hD.1]
  have h2 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  rcases le_total r (h / 2 ^ k) with hc | hc
  · have h₁ := pow_le_pow_left₀ hA₀.le (scale_le hW ha hR ht₀ hr hc hA hD) 2
    calc A ^ 2 ≤ R ^ 2 * 1 * D ^ 2 := by linarith [mul_pow R D 2]
      _ ≤ _ := by gcongr
  · refine (scale_sq hW ht₀ hl hc hD hA).trans ?_
    have hl₀ : 0 < h / 2 ^ k := by linarith
    have h₁ : r / (h / 2 ^ k) ≤ 2 ^ k := by
      rw [div_le_iff₀ hl₀, mul_div_cancel₀ _ (by positivity)]
      exact hrh
    calc _ ≤ 1 * 2 ^ k * D ^ 2 := by rw [one_mul]; gcongr
      _ ≤ _ := by gcongr

/-- From a number K on, the velocity of h / 2^K exceeds all velocities of the window. -/
lemma top_level {m : ℝ} (hb : b < 1 / 2) (k₀ : ℕ) : ∃ K : ℕ, k₀ ≤ K ∧
    ∀ (S : Type*) [MeasurableSpace S] (X : Diagram S) (h B D : ℝ), 1 ≤ R →
      Ratios (IsScale X) a b R t₀ → 1 ≤ t₀ → t₀ ≤ h / 2 ^ K → IsScale X h B →
        IsScale X (h / 2 ^ K) D → 2 * m ^ 2 * (R * B) ^ 2 ≤ 2 ^ K * D ^ 2 := by
  have hg : (1:ℝ) < 2 ^ (1 - 2 * b) := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * m ^ 2 * R ^ 4) hg
  refine ⟨k₀ + n, Nat.le_add_right _ _, fun S _ X h B D hR hW ht₀ hl hB hD => ?_⟩
  have hB₀ : 0 < B := by linarith [hB.1]
  have hD₀ : 0 < D := by linarith [hD.1]
  have hR₀ : 0 < R := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = k₀ + n := ⟨_, rfl⟩
  rw [← hK] at hl hD ⊢
  have h2 : (1:ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have h2₀ : (0:ℝ) < 2 ^ K := by positivity
  have hh : 0 < h := by
    have := (lt_of_lt_of_le (by linarith) hl : 0 < h / 2 ^ K)
    rwa [lt_div_iff₀ h2₀, zero_mul] at this
  have h₁ := (hW _ h D B hl (div_le_self hh.le h2) hD hB).2.1
  have e : h / (h / 2 ^ K) = 2 ^ K := by field_simp
  rw [e, div_le_iff₀ hD₀] at h₁
  have h₂ := pow_le_pow_left₀ hB₀.le h₁ 2
  have h₃ : (((2:ℝ) ^ K) ^ b) ^ 2 * (2 ^ (1 - 2 * b)) ^ K = 2 ^ K := by
    rw [← Real.rpow_natCast ((2:ℝ) ^ (1 - 2 * b)) K, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2:ℝ) K, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have h₄ : 2 * m ^ 2 * R ^ 4 ≤ ((2:ℝ) ^ (1 - 2 * b)) ^ K :=
    hn.le.trans (pow_le_pow_right₀ hg.le (by omega))
  calc 2 * m ^ 2 * (R * B) ^ 2 = 2 * m ^ 2 * R ^ 2 * B ^ 2 := by ring
    _ ≤ 2 * m ^ 2 * R ^ 2 * (R * (2 ^ K) ^ b * D) ^ 2 := by gcongr
    _ = ((2 ^ K) ^ b) ^ 2 * (2 * m ^ 2 * R ^ 4) * D ^ 2 := by ring
    _ ≤ ((2 ^ K) ^ b) ^ 2 * (2 ^ (1 - 2 * b)) ^ K * D ^ 2 := by gcongr
    _ = _ := by rw [h₃]

end TetrominoDeposition.Mix.GridCost
