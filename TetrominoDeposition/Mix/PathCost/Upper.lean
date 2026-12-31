/-
Le Chen. L:mix-a33: the upper bound at a tilt. E:mix-44 is used on k ⌈M⌉
pieces, where k makes the scale of a piece so small that the price of its displacement beats
the tilt. For an integer M these pieces refine the M pieces of length r.
-/
module

public import TetrominoDeposition.Mix.PathCost.Lower
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

universe v

open MeasureTheory Set

namespace TetrominoDeposition.Mix.PathCost

open Ages (Diagram)
open Cell.PhysicalScale (invScale)

section Sums

/-- The displacements on blocks of k steps are at most those on the steps. -/
lemma sum_blocks (f : ℕ → ℝ) (k m : ℕ) :
    ∑ i ∈ Finset.range m, |f (k * (i+1)) - f (k * i)| ≤
      ∑ j ∈ Finset.range (k * m), |f (j+1) - f j| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, Finset.sum_range_add]
    refine add_le_add ih ?_
    have h := Finset.sum_range_sub (fun i => f (k * m + i)) k
    simp only [add_zero] at h
    rw [← h]
    exact Finset.abs_sum_le_sum_abs _ _

end Sums

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- Given sites at the ages i r are part of the sites at the ages j r / k. -/
lemma sites_refine {ω : S} {e r h : ℝ} (hh : 0 ≤ h) {k m : ℕ} (hk : 0 < k) (hr : r = k * h)
    {cs : List ℤ} {x y q : ℤ} (hp : pathOn X e (m * r) ω cs x y q) {b : ℕ → Bool} {p : ℕ → ℤ}
    (hs : ∀ i ≤ m, siteOn X e (m * r) ω cs x y q (i * r) (b i) (p i)) :
    ∃ (b' : ℕ → Bool) (p' : ℕ → ℤ), (∀ i, p' (k * i) = p i) ∧
      ∀ j ≤ k * m, siteOn X e ((k * m : ℕ) * h) ω cs x y q (j * h) (b' j) (p' j) := by
  classical
  have ht : (m:ℝ) * r = ((k * m : ℕ) : ℝ) * h := by
    rw [hr]
    push_cast
    ring
  rw [ht] at hp
  obtain ⟨p₀, h₀⟩ := sites_exist hh hp
  refine ⟨fun j => if k ∣ j then b (j / k) else false, fun j => if k ∣ j then p (j / k) else p₀ j,
    fun i => ?_, fun j hj => ?_⟩
  · simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left i hk]
  · by_cases hd : k ∣ j
    · obtain ⟨i, rfl⟩ := hd
      simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left i hk]
      have h1 := hs i (Nat.le_of_mul_le_mul_left hj hk)
      rw [ht] at h1
      have h2 : (i:ℝ) * r = ((k * i : ℕ) : ℝ) * h := by
        rw [hr]
        push_cast
        ring
      rwa [h2] at h1
    · simp only [hd, ite_false]
      exact h₀ j hj

/-- The price on one choice of sites, at the scale A of the whole pieces. -/
lemma price_at {P A a s K g : ℝ} (hP : 0 ≤ P) (hA : 0 < A) (ha : 0 < a) (hs : 0 ≤ s)
    (haA : 8 * (P + 1) * a ≤ A) (hK : 0 ≤ K) (h : s / (4 * a ^ 2) - K ≤ g / a) :
    2 * ((P + 1) * s / A ^ 2) - K ≤ g / A := by
  have h2 : a / A ≤ 1 := by
    rw [div_le_one hA]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h (div_pos ha hA).le
  have h4 : g / a * (a / A) = g / A := by field_simp
  have h5 : 2 * ((P + 1) * s / A ^ 2) ≤ s / (4 * a ^ 2) * (a / A) := by
    have h6 : s / (4 * a ^ 2) * (a / A) = s / (4 * a * A) := by field_simp
    rw [h6, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 := mul_le_mul_of_nonneg_left haA (mul_nonneg hs hA.le)
    linarith
  have h8 := mul_le_mul_of_nonneg_left h2 hK
  rw [h4, sub_mul] at h3
  linarith

/-- The arithmetic at one path: s₀ is the sum of the displacements between ordinary sites, which
add up to d, and s is the sum for the given sites. The two prices are averaged. -/
lemma tilt_absorb {P A a s₀ s d lam K g : ℝ} (hP : 0 ≤ P) (hA : 0 < A) (ha : 0 < a)
    (haA : 8 * (P + 1) * a ≤ A) (hlam : |lam| ≤ P) (hd : |d| ≤ s₀) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (h₀ : s₀ / (4 * a ^ 2) - K ≤ g / a) (h : s / (4 * a ^ 2) - K ≤ g / a) :
    lam * d / A ^ 2 - g / A ≤ K - s / A ^ 2 := by
  have hs₀ : 0 ≤ s₀ := (abs_nonneg d).trans hd
  have h1 : lam * d ≤ (P + 1) * s₀ := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul (by linarith) hd (abs_nonneg _) (by linarith)
  have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ A ^ 2 by positivity)
  have h3 : s / A ^ 2 ≤ (P + 1) * s / A ^ 2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hs (by linarith)) (by positivity)
  have h4 := price_at hP hA ha hs₀ haA hK h₀
  have h5 := price_at hP hA ha hs haA hK h
  linarith

/-- The upper bound of L:mix-a33 at the tilts |lam| ≤ P. -/
theorem uniformTiltUpper (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v})
    (HD : UniformDisplacement.{v}) (P : ℝ) (hP : 0 ≤ P) : ∃ U t₁ : ℝ, 1 ≤ U ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A e u M : ℝ),
      t₁ ≤ r → IsScale X r A → 0 ≤ e → 1 ≤ u → 1 ≤ M → ∀ D z : ℝ, 1 ≤ D →
        X.law.real (paysTilted X e r A z D P (U * (1 + Real.log D)) u M)ᶜ ≤ Real.exp (-u) := by
  obtain ⟨C, t₂, hC, ht₂, H⟩ := uniformCostPieces HD
  obtain ⟨s₀, hs₀, HI⟩ := scale_inv HS
  obtain ⟨α, β, R, t₀, hα, -, -, hR, ht₀, HR⟩ := HP
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨k, hk⟩ := exists_nat_ge ((8 * (P + 1) * R) ^ α⁻¹)
  have hx1 : 1 ≤ 8 * (P + 1) * R := by nlinarith
  have hk1 : (1:ℝ) ≤ k := (Real.one_le_rpow hx1 (inv_nonneg.2 hα.le)).trans hk
  have hk0 : 0 < k := by exact_mod_cast one_pos.trans_le hk1
  have hka : 8 * (P + 1) * R ≤ (k:ℝ) ^ α := by
    have h1 := Real.rpow_le_rpow (by positivity) hk hα.le
    rwa [Real.rpow_inv_rpow (by positivity) hα.ne'] at h1
  set T := max (max s₀ t₂) t₀ with hT
  have hTs : s₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTt : t₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT0 : t₀ ≤ T := le_max_right _ _
  have hT1 : 1 ≤ T := hs₀.trans hTs
  have hlk : 0 ≤ Real.log (2 * k + 2) := Real.log_nonneg (by linarith)
  have hC0 : 0 < C := by linarith
  have hU1 : 1 ≤ 2 * k * (C * (1 + Real.log (2 * k + 2))) := one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_mul_of_one_le_of_one_le hC (by linarith))
  refine ⟨2 * k * (C * (1 + Real.log (2 * k + 2))), 2 * k * T, hU1,
    one_le_mul_of_one_le_of_one_le (by linarith) hT1, ?_⟩
  intro S _ X r A e u M hr hA he hu hM D z hD
  have hA0 : 0 < A := one_pos.trans_le hA.1
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hM0 : 0 < M := by linarith
  have hL := Real.log_nonneg hD
  set m := ⌈M⌉₊ with hm
  have hm1 : M ≤ m := Nat.le_ceil M
  have hm2 : (m:ℝ) ≤ 2 * M := by linarith [Nat.ceil_lt_add_one hM0.le]
  have hm0 : 0 < (m:ℝ) := hM0.trans_le hm1
  set h := M * r / (k * m : ℕ) with hh
  have hl0 : 0 < ((k * m : ℕ) : ℝ) := by push_cast; positivity
  have hh0 : 0 < h := by positivity
  have hMr : ((k * m : ℕ) : ℝ) * h = M * r := by rw [hh]; field_simp
  have hhk : (k:ℝ) * h ≤ r := by
    have h1 : (m:ℝ) * (k * h) = M * r := by rw [← hMr]; push_cast; ring
    have h2 := mul_le_mul_of_nonneg_right hm1 hr0.le
    exact le_of_mul_le_mul_left (h1.trans_le h2) hm0
  have hhr : r ≤ 2 * k * h := by
    have h1 : M * (2 * k * h) = 2 * M * (k * h) := by ring
    have h2 := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ k * h by positivity)
    have h3 : (m:ℝ) * (k * h) = M * r := by rw [← hMr]; push_cast; ring
    exact le_of_mul_le_mul_left (by linarith : M * r ≤ M * (2 * k * h)) hM0
  have hTh : T ≤ h := le_of_mul_le_mul_left (hr.trans hhr) (by positivity)
  have hhr' : h ≤ r := (le_mul_of_one_le_left hh0.le hk1).trans hhk
  have ha := HI S X h (hTs.trans hTh)
  set a := invScale X.speed h with ha'
  have ha0 : 0 < a := one_pos.trans_le ha.1
  obtain ⟨hlow, -, hsq⟩ := HR S X h r a A (hT0.trans hTh) hhr' ha hA
  have haA : 8 * (P + 1) * a ≤ A := by
    have h1 : (k:ℝ) ^ α ≤ (r / h) ^ α :=
      Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hh0).2 hhk) hα.le
    have h2 := (div_le_iff₀ hR0).1 hlow
    have h3 : 8 * (P + 1) * R ≤ A / a * R := (hka.trans h1).trans h2
    exact (le_div_iff₀ ha0).1 (le_of_mul_le_mul_right h3 hR0)
  have hAa : A ^ 2 ≤ 2 * k * a ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg hA0.le ha0.le) hsq 2
    rw [Real.sq_sqrt (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hh0).2 hhr) (by positivity))
  -- the bins of the starts
  set N := ⌈D * M * (2 * k)⌉₊ with hN
  obtain ⟨F, hF, hFc⟩ := starts_cover (W := a ^ 2) (V := D * M * A ^ 2) (by positivity) z N (by
    have h1 := mul_le_mul_of_nonneg_left hAa (show 0 ≤ D * M by positivity)
    have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil (D * M * (2 * k)))
      (show 0 ≤ a ^ 2 by positivity)
    linarith)
  have hDM : 1 ≤ D * M := one_le_mul_of_one_le_of_one_le hD hM
  have hcard : (F.card : ℝ) ≤ (2 * k + 2) * D * (k * m : ℕ) := by
    have h1 : (F.card : ℝ) ≤ N + 1 := by exact_mod_cast hF
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ D * M * (2 * k) by positivity)).le
    have h3 : D * M ≤ D * (k * m : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (hm1.trans (le_mul_of_one_le_left hm0.le hk1)) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (k:ℝ) + 2 by positivity)
    linarith
  have hD' : 1 ≤ (2 * k + 2) * D := one_le_mul_of_one_le_of_one_le (by linarith) hD
  have hev := H S X h a ((2 * k + 2) * D) e u (k * m) F (hTt.trans hTh) ha hD' he hu
    (Nat.mul_pos hk0 (Nat.ceil_pos.2 hM0)) hcard
  refine (measureReal_mono ?_).trans hev
  refine compl_subset_compl.2 fun ω hω cs x y q hp hy lam hlam => ?_
  set c := C * (1 + Real.log ((2 * k + 2) * D)) with hc
  have hc0 : 0 ≤ c := mul_nonneg hC0.le (by linarith [Real.log_nonneg hD'])
  have hK : c * ((k * m : ℕ) + u) ≤
      2 * k * (C * (1 + Real.log (2 * k + 2))) * (1 + Real.log D) * (M + u) := by
    have h1 : c ≤ C * (1 + Real.log (2 * k + 2)) * (1 + Real.log D) := by
      rw [hc, Real.log_mul (by positivity) (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC0.le
      nlinarith [mul_nonneg hlk hL]
    have h2 : ((k * m : ℕ) : ℝ) + u ≤ 2 * k * (M + u) := by
      push_cast
      have h3 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ (k:ℝ) by positivity)
      have h4 : 1 * u ≤ 2 * k * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have hc1 : 0 ≤ c * ((k * m : ℕ) + u) := mul_nonneg hc0 (by positivity)
  have hy' := hFc y hy
  have hp' : pathOn X e ((k * m : ℕ) * h) ω cs x y q := by rwa [hMr]
  obtain ⟨p₀, hs₀⟩ := sites_exist hh0.le hp'
  obtain ⟨h0, hl⟩ := sites_ends hs₀
  have hd : |(x:ℝ) - y| ≤ ∑ j ∈ Finset.range (k * m), |(p₀ (j+1) : ℝ) - p₀ j| := by
    rw [← h0, ← hl, ← Finset.sum_range_sub (fun i => (p₀ i : ℝ)) (k * m)]
    exact Finset.abs_sum_le_sum_abs _ _
  -- one bound for every choice of the sites at the short pieces
  have key : ∀ (b : ℕ → Bool) (p : ℕ → ℤ), (∀ j ≤ k * m,
      siteOn X e ((k * m : ℕ) * h) ω cs x y q (j * h) (b j) (p j)) →
      lam * ((x:ℝ) - y) / A ^ 2 - pathCost X (M * r) q / A ≤
        2 * k * (C * (1 + Real.log (2 * k + 2))) * (1 + Real.log D) * (M + u) -
          (∑ j ∈ Finset.range (k * m), |(p (j+1) : ℝ) - p j|) / A ^ 2 := by
    intro b p hs
    have h1 := hω cs x y q hp' hy' _ p₀ hs₀
    have h2 := hω cs x y q hp' hy' b p hs
    rw [hMr] at h1 h2
    have h3 := tilt_absorb hP hA0 ha0 haA hlam hd (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      hc1 h1 h2
    linarith
  constructor
  · have h2 := key _ p₀ hs₀
    have h3 := div_le_div_of_nonneg_right hd (show 0 ≤ A ^ 2 by positivity)
    linarith
  · rintro m' rfl b p hs
    have hmm : m = m' := by rw [hm, Nat.ceil_natCast]
    have hrk : r = k * h := by
      have h1 : (m:ℝ) * (k * h) = m * r := by
        rw [hmm, ← hMr, hmm]
        push_cast
        ring
      exact (mul_left_cancel₀ hm0.ne' h1).symm
    obtain ⟨b', p', hpp, hs'⟩ := sites_refine hh0.le hk0 hrk hp hs
    have h1 := sum_blocks (fun j => (p' j : ℝ)) k m'
    simp only [hpp] at h1
    rw [← hmm] at h1 hs'
    have h3 := key b' p' hs'
    have h4 := div_le_div_of_nonneg_right h1 (show 0 ≤ A ^ 2 by positivity)
    rw [hmm] at h3 h4
    linarith

end TetrominoDeposition.Mix.PathCost
