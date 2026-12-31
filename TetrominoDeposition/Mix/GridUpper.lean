/-
Le Chen. Towards L:mix-grid: the upper bound of E:mix-47 for one pair of
ages. The joins L:mix-a36 at the lengths h / 2^k are used from a number k₀ on, so that every
number of intervals is at least a power of log m. No interpolation is needed for few
intervals: the velocity only grows with k, so k₀ serves all smaller ones. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.GridLevel
public import TetrominoDeposition.Mix.JoinsTarget
public import TetrominoDeposition.Mix.ScaleTarget
import TetrominoDeposition.Mix.TiltedGood
import TetrominoDeposition.Mix.TiltedShape
import TetrominoDeposition.Shells.Tilted.Upper

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.GridCost

open Ages (Diagram)
open Shells.Dual (phi values)

universe v

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- All sites within w of z are joined over [e, e + h], at a cost of the order of h φ up to an error
on the scale B. Here ℓ stands for log m. -/
def joined (e h B z w C p l : ℝ) : Set S :=
  {ω | ∀ x y : ℤ, |(x:ℝ) - z| ≤ w → |(y:ℝ) - z| ≤ w → Connects X e (e + h) y x
    (C * (h * phi X.speed (((x:ℝ) - y) / h)) + C * B * l ^ p) ω}

/-- The joins at all lengths h / 2^k with k₀ ≤ k ≤ K, between all sites of the window whose
velocity is at most the one of that length. -/
def levels (e h z Q C : ℝ) (D : ℕ → ℝ) (k₀ K : ℕ) : Set S :=
  {ω | ∀ k, k₀ ≤ k → k ≤ K → ∀ x y : ℤ, |(x:ℝ) - z| ≤ Q * 2 ^ k * D k ^ 2 →
    |(y:ℝ) - z| ≤ Q * 2 ^ k * D k ^ 2 → |(x:ℝ) - y| ≤ 2 ^ k * D k ^ 2 →
      Connects X e (e + h) y x (C * 2 ^ k * D k) ω}

variable {X}

lemma levels_fail {c ν C r₂ A₃ e h z Q : ℝ} {D : ℕ → ℝ} {k₀ K : ℕ} (hC : 1 ≤ C) (hQ : 1 ≤ Q)
    (hL : ∀ r A M e z₁ z₂ : ℝ, r₂ ≤ r → 1 ≤ M → IsScale X r A → 0 ≤ e →
      |z₁ - z₂| ≤ 3 * M * A ^ 2 → X.law.real (joinsBins X e (e + M * r) A (C * M * A) z₁ z₂)ᶜ ≤
        C * Real.exp (-(c * M ^ ν)))
    (htail : ∀ (Y : ℝ) (n : ℕ), 1 ≤ Y →
      (∑ j ∈ Finset.range n, (Y*2^j)^2*Real.exp (-(c*(Y*2^j)^ν))) ≤ A₃*Real.exp (-(c/2*Y^ν)))
    (he : 0 ≤ e) (hk : k₀ ≤ K) (hD : ∀ k ≤ K, r₂ ≤ h / 2 ^ k ∧ IsScale X (h / 2 ^ k) (D k)) :
    X.law.real (levels X e h z Q C D k₀ K)ᶜ ≤
      25 * Q ^ 2 * C * (A₃ * Real.exp (-(c/2*(2 ^ k₀)^ν))) := by
  classical
  have := X.prob
  let G : ℕ → ℕ := fun k => ⌈Q * 2 ^ k⌉₊
  let bins : ℕ → Finset (ℤ × ℤ) := fun k =>
    Finset.Icc (-(G k:ℤ)) (G k) ×ˢ Finset.Icc (-(G k:ℤ)) (G k)
  let E : ℕ → ℤ × ℤ → Set S := fun k p =>
    {ω | |(z + p.1 * D k ^ 2) - (z + p.2 * D k ^ 2)| ≤ 3 * 2 ^ k * D k ^ 2 ∧
      ω ∉ joinsBins X e (e + 2 ^ k * (h / 2 ^ k)) (D k) (C * 2 ^ k * D k) (z + p.1 * D k ^ 2)
        (z + p.2 * D k ^ 2)}
  have hsub : (levels X e h z Q C D k₀ K)ᶜ ⊆
      ⋃ i ∈ Finset.range (K - k₀ + 1), ⋃ p ∈ bins (k₀ + i), E (k₀ + i) p := by
    intro ω hω
    by_contra hn
    refine hω fun k h₀ h₁ x y hx hy hxy => ?_
    have h2 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hDk : 0 < D k := by linarith [(hD k h₁).2.1]
    have hw : 0 < D k ^ 2 := by positivity
    have hG : Q * 2 ^ k * D k ^ 2 ≤ G k * D k ^ 2 :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) hw.le
    obtain ⟨a, ha, ha'⟩ := near_bin hw (hx.trans hG)
    obtain ⟨b, hb, hb'⟩ := near_bin hw (hy.trans hG)
    have hE : ω ∉ E k (a, b) := fun h₂ => hn <| by
      refine mem_iUnion₂.2 ⟨k - k₀, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.add_sub_cancel' h₀]
      exact mem_iUnion₂.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, h₂⟩
    have hab : |(z + a * D k ^ 2) - (z + b * D k ^ 2)| ≤ 3 * 2 ^ k * D k ^ 2 := by
      have e₁ : (z + a * D k ^ 2) - (z + b * D k ^ 2) =
          -((x:ℝ) - (z + a * D k ^ 2)) + ((x:ℝ) - y) + ((y:ℝ) - (z + b * D k ^ 2)) := by ring
      rw [e₁]
      have h₃ := abs_add_three (-((x:ℝ) - (z + a * D k ^ 2))) ((x:ℝ) - y)
        ((y:ℝ) - (z + b * D k ^ 2))
      rw [abs_neg] at h₃
      have h₄ : 1 * D k ^ 2 ≤ 2 ^ k * D k ^ 2 := mul_le_mul_of_nonneg_right h2 hw.le
      linarith
    have hj : ω ∈ joinsBins X e (e + 2 ^ k * (h / 2 ^ k)) (D k) (C * 2 ^ k * D k)
        (z + a * D k ^ 2) (z + b * D k ^ 2) := by
      by_contra h₃
      exact hE ⟨hab, h₃⟩
    have h₅ := hj y x (hb'.trans (by linarith)) (ha'.trans (by linarith))
    rwa [mul_div_cancel₀ _ (by positivity)] at h₅
  have hone : ∀ k ≤ K, ∀ p, X.law.real (E k p) ≤ C * Real.exp (-(c * (2 ^ k) ^ ν)) := by
    intro k hk p
    by_cases h₁ : |(z + p.1 * D k ^ 2) - (z + p.2 * D k ^ 2)| ≤ 3 * 2 ^ k * D k ^ 2
    · refine (measureReal_mono fun ω hω => ?_).trans
        (hL (h / 2 ^ k) (D k) (2 ^ k) e _ _ (hD k hk).1 (one_le_pow₀ (by norm_num)) (hD k hk).2
          he h₁)
      exact hω.2
    · have : E k p = ∅ := by
        ext ω
        exact ⟨fun hω => h₁ hω.1, fun hω => hω.elim⟩
      rw [this, measureReal_empty]
      positivity
  have hcard : ∀ k, ((bins k).card : ℝ) ≤ 25 * Q ^ 2 * (2 ^ k) ^ 2 := by
    intro k
    have h2 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h₁ : (1:ℝ) ≤ Q * 2 ^ k := one_le_mul_of_one_le_of_one_le hQ h2
    have h₂ : (G k : ℝ) < Q * 2 ^ k + 1 := Nat.ceil_lt_add_one (by linarith)
    have h₃ : (2 * (G k : ℝ) + 1) ≤ 5 * (Q * 2 ^ k) := by linarith
    rw [Finset.card_product, Nat.cast_mul, card_bins]
    calc _ ≤ (5 * (Q * 2 ^ k)) * (5 * (Q * 2 ^ k)) := by gcongr
      _ = _ := by ring
  calc X.law.real (levels X e h z Q C D k₀ K)ᶜ
      ≤ X.law.real (⋃ i ∈ Finset.range (K - k₀ + 1), ⋃ p ∈ bins (k₀ + i), E (k₀ + i) p) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ Finset.range (K - k₀ + 1), X.law.real (⋃ p ∈ bins (k₀ + i), E (k₀ + i) p) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range (K - k₀ + 1), 25 * Q ^ 2 * C *
          ((2 ^ k₀ * 2 ^ i) ^ 2 * Real.exp (-(c * (2 ^ k₀ * 2 ^ i) ^ ν))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_sum fun p _ => hone (k₀ + i) (by omega) p).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← pow_add]
        calc _ ≤ 25 * Q ^ 2 * (2 ^ (k₀ + i)) ^ 2 * (C * Real.exp (-(c * (2 ^ (k₀ + i)) ^ ν))) :=
              mul_le_mul_of_nonneg_right (hcard _) (by positivity)
          _ = _ := by ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (htail _ _ (one_le_pow₀ (by norm_num))) (by positivity)

/-- The number k₀, for l = log m. -/
lemma first_level {c ν Y l : ℝ} (hc : 0 < c) (hν : 0 < ν) (hY : c ≤ Y) (hl : 1 ≤ l) :
    ∃ k₀ : ℕ, Y * l ≤ c * (2 ^ k₀) ^ ν ∧ (2:ℝ) ^ k₀ ≤ 2 * (Y / c) ^ ν⁻¹ * l ^ ν⁻¹ := by
  have hY₀ : 0 < Y := by linarith
  have h₁ : 1 ≤ Y / c := (one_le_div hc).2 hY
  have h₂ : 1 ≤ (Y / c * l) ^ ν⁻¹ :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le h₁ hl) (inv_pos.2 hν).le
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near h₂ (by norm_num : (1:ℝ) < 2)
  refine ⟨n + 1, ?_, ?_⟩
  · have h₃ := Real.rpow_le_rpow (by positivity) hn'.le hν.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hν.ne', Real.rpow_one] at h₃
    calc Y * l = c * (Y / c * l) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hc.le
  · rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), pow_succ]
    linarith

/-- The bound for one pair of ages. -/
theorem pair_upper (hS : UniformScale.{v}) (hW : UniformPowerRatio.{v}) (hU : UniformDualCost.{v})
    (hJ : UniformLongJoins.{v}) :
    ∃ (C p : ℝ) (r₀ : ℕ → ℝ), 1 ≤ C ∧ 2 ≤ p ∧ (∀ m, 1 ≤ r₀ m) ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ) (r A h B e z : ℝ), 3 ≤ m →
        r₀ m ≤ r → r ≤ h → IsScale X r A → IsScale X h B → 0 ≤ e →
          X.law.real (joined X e h B z (m ^ 2 * A ^ 2) C p (Real.log m))ᶜ ≤
            Real.exp (-(20 * Real.log m)) := by
  have hsh := TiltedParts.shape_exists hS hU
  obtain ⟨_, _, s₀, _, _, _, hS⟩ := hS
  obtain ⟨a, b, R, t₀, ha, -, hb, hR, ht₀, hW⟩ := hW
  obtain ⟨⟨c₁, C₁, _, h₁, t₁, hc₁, hC₁, _, hh₁, _, hU⟩, _⟩ := hU
  obtain ⟨c, ν, hc, hν, hν₁, hJ⟩ := hJ
  obtain ⟨C₂, r₂, hC₂, -, hJ⟩ := hJ 3 (by norm_num)
  obtain ⟨_, _, t₃, _, _, _, hsh⟩ := hsh
  obtain ⟨A₃, hA₃, htail⟩ := Shells.Tilted.scale_tail hc hν
  have hR₀ : 0 < R := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + 25 * R ^ 4 * C₂ * A₃ := ⟨_, rfl⟩
  have hQ₁ : 1 ≤ Q := by rw [hQ]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = c / 2 + (24 + Real.log Q) := ⟨_, rfl⟩
  have hYQ : 24 + Real.log Q ≤ Y := by linarith
  have hYc : c / 2 ≤ Y := by linarith [Real.log_nonneg hQ₁]
  have hc₂ : 0 < c / 2 := by linarith
  have hY₀ : 0 < Y := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 + max (max s₀ t₀) (max (max t₁ r₂) t₃) := ⟨_, rfl⟩
  have hT₁ : s₀ ≤ T ∧ t₀ ≤ T ∧ t₁ ≤ T ∧ r₂ ≤ T ∧ t₃ ≤ T := by
    have i₁ := le_max_left (max s₀ t₀) (max (max t₁ r₂) t₃)
    have i₂ := le_max_right (max s₀ t₀) (max (max t₁ r₂) t₃)
    have i₃ := le_max_left s₀ t₀
    have i₄ := le_max_right s₀ t₀
    have i₅ := le_max_left (max t₁ r₂) t₃
    have i₆ := le_max_right (max t₁ r₂) t₃
    have i₇ := le_max_left t₁ r₂
    have i₈ := le_max_right t₁ r₂
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hTs, hTt, hTu, hTr, hTh⟩ := hT₁
  have hT₀ : 1 ≤ T := by linarith
  -- the numbers k₀ and K for each m
  have hlev : ∀ m : ℕ, ∃ k₀ K : ℕ, k₀ ≤ K ∧ (3 ≤ m →
      Y * Real.log m ≤ c / 2 * (2 ^ k₀) ^ ν ∧
      (2:ℝ) ^ k₀ ≤ 2 * (Y / (c / 2)) ^ ν⁻¹ * Real.log m ^ ν⁻¹) ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (h B D : ℝ), 1 ≤ R →
        Ratios (IsScale X) a b R t₀ → 1 ≤ t₀ → t₀ ≤ h / 2 ^ K → IsScale X h B →
          IsScale X (h / 2 ^ K) D → 2 * (m:ℝ) ^ 2 * (R * B) ^ 2 ≤ 2 ^ K * D ^ 2 := by
    intro m
    by_cases hm : 3 ≤ m
    · obtain ⟨k₀, h₂, h₃⟩ := first_level hc₂ hν hYc (one_le_log hm)
      obtain ⟨K, h₄, h₅⟩ := top_level (a := a) (R := R) (t₀ := t₀) (m := (m:ℝ)) hb k₀
      exact ⟨k₀, K, h₄, fun _ => ⟨h₂, h₃⟩, h₅⟩
    · obtain ⟨K, h₄, h₅⟩ := top_level (a := a) (R := R) (t₀ := t₀) (m := (m:ℝ)) hb 0
      exact ⟨0, K, h₄, fun h => absurd h hm, h₅⟩
  choose k₀ K hkK hfirst htop using hlev
  obtain ⟨C₄, hC₄⟩ : ∃ C₄ : ℝ, C₄ = C₂ * (C₁ * (2 * R ^ 2) ^ h₁ / c₁) := ⟨_, rfl⟩
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = C₂ * (2 * (Y / (c / 2)) ^ ν⁻¹) * R := ⟨_, rfl⟩
  have hC₄₀ : 0 < C₄ := by rw [hC₄]; positivity
  have hC₅₀ : 0 < C₅ := by rw [hC₅]; positivity
  refine ⟨1 + C₄ + C₅, ν⁻¹, fun m => 2 ^ K m * T, by linarith, ?_,
    fun m => one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hT₀, ?_⟩
  · rw [le_inv_comm₀ (by norm_num) hν]; linarith
  intro S _ X m r A h B e z hm hr hrh hA hB he
  have hrat : Ratios (IsScale X) a b R t₀ := fun r t A B => hW S X r t A B
  have h2K : (1:ℝ) ≤ 2 ^ K m := one_le_pow₀ (by norm_num)
  have hTr₀ : T ≤ r := (le_mul_of_one_le_left (by linarith) h2K).trans hr
  have hh : 0 < h := by linarith
  have hA₀ : 0 < A := by linarith [hA.1]
  have hB₀ : 0 < B := by linarith [hB.1]
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hlen : ∀ k ≤ K m, T ≤ h / 2 ^ k := fun k hk => by
    rw [le_div_iff₀ (by positivity)]
    calc T * 2 ^ k ≤ T * 2 ^ K m := by gcongr; norm_num
      _ = 2 ^ K m * T := mul_comm _ _
      _ ≤ h := hr.trans hrh
  have hex : ∀ k, ∃ D, k ≤ K m → IsScale X (h / 2 ^ k) D := fun k => by
    by_cases hk : k ≤ K m
    · obtain ⟨D, hD⟩ := (hS S X _ (hTs.trans (hlen k hk))).1.exists
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose D hD using hex
  have hD₀ : ∀ k ≤ K m, 0 < D k := fun k hk => by linarith [(hD k hk).1]
  obtain ⟨hY₁, hY₂⟩ := hfirst m hm
  have hfail := levels_fail (X := X) (z := z) (Q := m ^ 2 * R ^ 2) (D := D) hC₂
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm₁) (one_le_pow₀ hR))
    (fun r A M e z₁ z₂ => hJ S X r A M e z₁ z₂) htail he (hkK m)
    (fun k hk => ⟨hTr.trans (hlen k hk), hD k hk⟩)
  have hl := one_le_log hm
  refine (measureReal_mono (compl_subset_compl.2 fun ω hω => ?_)).trans (hfail.trans ?_)
  · -- the deterministic part
    intro x y hx hy
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = |((x:ℝ) - y) / h| := ⟨_, rfl⟩
    have hxy : |(x:ℝ) - y| ≤ 2 * m ^ 2 * A ^ 2 := by
      have := abs_sub_le (x:ℝ) z y
      rw [abs_sub_comm z] at this
      linarith
    have hAB := pow_le_pow_left₀ hA₀.le (scale_le hrat ha hR ht₀ (hTt.trans hTr₀) hrh hA hB) 2
    have htopm := htop m S X h B (D (K m)) hR hrat ht₀ (hTt.trans (hlen _ le_rfl)) hB
      (hD _ le_rfl)
    have hwtop : w ≤ 2 ^ K m * D (K m) ^ 2 / h := by
      rw [hw, abs_div, abs_of_pos hh]
      refine div_le_div_of_nonneg_right (hxy.trans (le_trans ?_ htopm)) hh.le
      gcongr
    obtain ⟨k, hk₀, hk, hvk, hcase⟩ := pick (R := R) (k₀ := k₀ m) hh hD₀ (fun k hk =>
      scale_le hrat ha hR ht₀ (hTt.trans (hlen _ hk))
        (div_le_div_of_nonneg_left hh.le (by positivity) (pow_le_pow_right₀ (by norm_num)
          (Nat.le_succ k))) (hD _ hk) (hD k (by omega))) (hkK m) hwtop
    have hDk := hD₀ k hk
    have hwin := window_bins hrat ha hR ht₀ (hTt.trans hTr₀) hrh (hTt.trans (hlen k hk)) hA
      (hD k hk)
    have hwin' : (m:ℝ) ^ 2 * A ^ 2 ≤ m ^ 2 * R ^ 2 * 2 ^ k * D k ^ 2 := by
      calc _ ≤ (m:ℝ) ^ 2 * (R ^ 2 * 2 ^ k * D k ^ 2) := by gcongr
        _ = _ := by ring
    have hstep : |(x:ℝ) - y| ≤ 2 ^ k * D k ^ 2 := by
      rw [hw, abs_div, abs_of_pos hh] at hvk
      exact (div_le_div_iff_of_pos_right hh).1 hvk
    have hcon := hω k hk₀ hk x y (hx.trans hwin') (hy.trans hwin') hstep
    refine Connects.weaken hcon ?_
    have hphi₀ : 0 ≤ phi X.speed (((x:ℝ) - y) / h) := by
      obtain ⟨hfin, -⟩ := (hU S X _ _ (hTu.trans (hlen k hk)) (hD k hk)).2
      refine Shells.Dual.phi_nonneg (hfin _ ?_)
      rw [← hw]
      refine hvk.trans (le_of_eq ?_)
      field_simp
    have hlp : 0 ≤ Real.log m ^ ν⁻¹ := by positivity
    rcases hcase with hc₀ | ⟨hw₀, hc₀⟩
    · have hDB : D k ≤ R * B := scale_le hrat ha hR ht₀ (hTt.trans (hlen k hk))
        (div_le_self hh.le (one_le_pow₀ (by norm_num))) (hD k hk) hB
      calc C₂ * 2 ^ k * D k ≤ C₂ * (2 * (Y / (c / 2)) ^ ν⁻¹ * Real.log m ^ ν⁻¹) * (R * B) := by
            rw [hc₀] at hDB hDk ⊢; gcongr
        _ = C₅ * B * Real.log m ^ ν⁻¹ := by rw [hC₅]; ring
        _ ≤ (1 + C₄ + C₅) * B * Real.log m ^ ν⁻¹ := by gcongr; linarith
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · -- the dual cost at the velocity of the length h / 2^k
      obtain ⟨⟨hlow, -⟩, -, hmul, -⟩ := hU S X _ _ (hTu.trans (hlen k hk)) (hD k hk)
      have ev : D k ^ 2 / (h / 2 ^ k) = 2 ^ k * D k ^ 2 / h := by field_simp
      rw [ev] at hlow hmul
      have hj : 1 ≤ 2 ^ k * D k ^ 2 / h / w := (one_le_div hw₀).2 hvk
      have hj' : 2 ^ k * D k ^ 2 / h / w ≤ 2 * R ^ 2 := (div_le_iff₀ hw₀).2 hc₀
      have h₃ := hmul _ w hj hw₀ (by rw [div_mul_cancel₀ _ hw₀.ne'])
      rw [div_mul_cancel₀ _ hw₀.ne'] at h₃
      have hsym : phi X.speed w = phi X.speed (((x:ℝ) - y) / h) := by
        rw [hw]
        obtain ⟨⟨F, hF⟩, hsh⟩ := hsh S X T hTh
        exact TiltedVariance.phi_abs (hsh F hF).2 _
      rw [hsym] at h₃
      have h₄ : (2 ^ k * D k ^ 2 / h / w) ^ h₁ ≤ (2 * R ^ 2) ^ h₁ :=
        Real.rpow_le_rpow (by linarith) hj' hh₁.le
      have h₅ : c₁ * (D k / (h / 2 ^ k)) ≤
          C₁ * (2 * R ^ 2) ^ h₁ * phi X.speed (((x:ℝ) - y) / h) :=
        hlow.trans (h₃.trans (by gcongr))
      have h₆ : 2 ^ k * D k ≤
          C₁ * (2 * R ^ 2) ^ h₁ / c₁ * (h * phi X.speed (((x:ℝ) - y) / h)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
        have h₇ := mul_le_mul_of_nonneg_left h₅ hh.le
        have h₈ : h * (c₁ * (D k / (h / 2 ^ k))) = 2 ^ k * D k * c₁ := by field_simp
        rw [h₈] at h₇
        linarith
      calc C₂ * 2 ^ k * D k = C₂ * (2 ^ k * D k) := by ring
        _ ≤ C₂ * (C₁ * (2 * R ^ 2) ^ h₁ / c₁ * (h * phi X.speed (((x:ℝ) - y) / h))) := by gcongr
        _ = C₄ * (h * phi X.speed (((x:ℝ) - y) / h)) := by rw [hC₄]; ring
        _ ≤ (1 + C₄ + C₅) * (h * phi X.speed (((x:ℝ) - y) / h)) := by gcongr; linarith
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · -- the probability
    have hm₀ : (0:ℝ) < m := by linarith
    have h₃ : Real.exp (-(c / 2 * (2 ^ k₀ m) ^ ν)) ≤
        Real.exp (-(24 * Real.log m)) * Q⁻¹ := by
      have h₄ : (24 + Real.log Q) * Real.log m ≤ Y * Real.log m :=
        mul_le_mul_of_nonneg_right hYQ (by linarith)
      have h₅ : Real.log Q ≤ Real.log Q * Real.log m :=
        le_mul_of_one_le_right (Real.log_nonneg hQ₁) hl
      have h₆ : Q⁻¹ = Real.exp (-Real.log Q) := by rw [Real.exp_neg, Real.exp_log (by linarith)]
      rw [h₆, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h₄ : Real.exp (-(24 * Real.log m)) * (m:ℝ) ^ 4 = Real.exp (-(20 * Real.log m)) := by
      have : (m:ℝ) ^ 4 = Real.exp (4 * Real.log m) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hm₀]; norm_cast
      rw [this, ← Real.exp_add]
      congr 1
      ring
    calc 25 * (m ^ 2 * R ^ 2) ^ 2 * C₂ * (A₃ * Real.exp (-(c / 2 * (2 ^ k₀ m) ^ ν)))
        ≤ 25 * (m ^ 2 * R ^ 2) ^ 2 * C₂ * (A₃ * (Real.exp (-(24 * Real.log m)) * Q⁻¹)) := by
          gcongr
      _ = (25 * R ^ 4 * C₂ * A₃) * Q⁻¹ * (Real.exp (-(24 * Real.log m)) * m ^ 4) := by ring
      _ ≤ 1 * (Real.exp (-(24 * Real.log m)) * m ^ 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← div_eq_mul_inv, div_le_one (by linarith)]
          linarith
      _ = _ := by rw [one_mul, h₄]

end TetrominoDeposition.Mix.GridCost
