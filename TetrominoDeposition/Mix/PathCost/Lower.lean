/-
Le Chen. L:mix-a33: E:mix-45. E:mix-44 holds for all halvings of the
duration at once, and the last halving whose velocity is below that of the path gives the
lower bound.
-/
module

public import TetrominoDeposition.Mix.PathCost.Pieces
public import TetrominoDeposition.Mix.PathCost.Levels
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

universe v

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.PathCost

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Shells.Dual (Standing phi values u_eq)
open Shells.Dual.Standing (m₀ K one_le_m₀)
open Shells.Variables (Scales kappa)
open Cell.PhysicalScale (invScale)
open Cell.PhysicalModulus

lemma scale_inv (HS : UniformScale.{v}) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ), s₀ ≤ s →
      IsScale X s (invScale X.speed s) := by
  obtain ⟨_, _, s₀, _, _, hs₀, hS⟩ := HS
  refine ⟨s₀, hs₀, fun S _ X s hs => ?_⟩
  obtain ⟨A, hA, _⟩ := (hS S X s hs).1
  rwa [scale_eq (one_pos.trans_le (hs₀.trans hs)) hA]

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- A path has a site at each age i r, so it pays for its total displacement. -/
lemma pays_total {ω : S} {e r A L u : ℝ} {M : ℕ} {F : Finset ℝ} (hr : 0 ≤ r)
    (h : ω ∈ paysPieces X e r A L u M F) {cs : List ℤ} {x y q : ℤ}
    (hp : pathOn X e (M * r) ω cs x y q) (hy : ∃ c ∈ F, c ≤ y ∧ (y:ℝ) ≤ c + A ^ 2) :
    |(x:ℝ) - y| / (4 * A ^ 2) - L * (M + u) ≤ pathCost X (M * r) q / A := by
  obtain ⟨p, hp'⟩ := sites_exist hr hp
  obtain ⟨h0, hM⟩ := sites_ends hp'
  have h1 := h cs x y q hp hy (fun _ => false) p hp'
  have h2 : |(x:ℝ) - y| ≤ ∑ i ∈ Finset.range M, |(p (i+1) : ℝ) - p i| := by
    rw [← h0, ← hM, ← Finset.sum_range_sub (fun i => (p i : ℝ)) M]
    exact Finset.abs_sum_le_sum_abs _ _
  have h3 := div_le_div_of_nonneg_right h2 (show 0 ≤ 4 * A ^ 2 by positivity)
  linarith

lemma union_tail {P : Measure S} [IsProbabilityMeasure P] {E : ℕ → Set S} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, P.real (E i) ≤ a / 2 / 2 ^ i) : P.real (⋃ i, E i) ≤ a := by
  refine ENNReal.toReal_le_of_le_ofReal ha ((measure_iUnion_le E).trans ?_)
  have h1 (i : ℕ) : P (E i) ≤ ENNReal.ofReal (a / 2 / 2 ^ i) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h i)
  refine (tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (summable_geometric_two' a),
    tsum_geometric_two']

lemma level_tail (u : ℝ) (i : ℕ) : Real.exp (-(u + 2 ^ i)) ≤ Real.exp (-u) / 2 / 2 ^ i := by
  have h1 : ((i:ℝ) + 1) ≤ 2 ^ i := by exact_mod_cast Nat.succ_le_of_lt i.lt_two_pow_self
  have h2 : (2:ℝ) ^ (i+1) ≤ Real.exp (i+1) := by
    have h3 := pow_le_pow_left₀ zero_le_two
      (by linarith [Real.add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ Real.exp 1) (i+1)
    rwa [← Real.exp_natCast_mul, mul_one, Nat.cast_add_one] at h3
  have h4 : Real.exp (-(u + 2 ^ i)) ≤ Real.exp (-u) * Real.exp (-(i+1)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine h4.trans ?_
  rw [Real.exp_neg (i+1), div_div, ← pow_succ', div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (Real.exp_pos _).le

/-- The bound at the last level: r is the age of a piece, B its scale and N the number of pieces. -/
lemma high_level {c N r B A u w f L P d : ℝ} (hc : 1 ≤ c) (hN : 1 ≤ N) (hr : 0 < r) (hB : 0 < B)
    (hBA : B ≤ A) (hu : 1 ≤ u) (hL : 0 < L) (hd : d = w * (N * r))
    (hw : 16 * c * (B ^ 2 / r) ≤ w) (hP : d / (4 * B ^ 2) - c * (N + (u + N)) ≤ P / B)
    (hf : r * f ≤ L * B) : N * r * f / L - (3 * c + 1) * u * A ≤ P := by
  have hN0 : 0 < N := one_pos.trans_le hN
  have h3 : 4 * c * N ≤ d / (4 * B ^ 2) := by
    rw [mul_div_assoc', div_le_iff₀ hr] at hw
    rw [le_div_iff₀ (by positivity), hd]
    have h5 := mul_le_mul_of_nonneg_left hw hN0.le
    linarith
  have h4 : 2 * c * N - c * u ≤ P / B := by linarith
  have h5 := (le_div_iff₀ hB).1 h4
  have h6 : N * r * f / L ≤ N * B := by
    rw [div_le_iff₀ hL]
    have h7 := mul_le_mul_of_nonneg_left hf hN0.le
    linarith
  have h7 : 1 * (N * B) ≤ 2 * c * (N * B) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h9 : c * u ≤ (3 * c + 1) * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h8 : c * u * B ≤ (3 * c + 1) * u * A := mul_le_mul h9 hBA hB.le (by positivity)
  linarith

/-- The bound for small velocities, from one piece. -/
lemma low_level {c A u g L P d : ℝ} (hc : 1 ≤ c) (hA : 0 < A) (hu : 1 ≤ u) (hL : 0 < L)
    (hd : 0 ≤ d) (hP : d / (4 * A ^ 2) - c * (1 + (u + 1)) ≤ P / A) (hg : g ≤ L * A) :
    g / L - (3 * c + 1) * u * A ≤ P := by
  have h3 : g / L ≤ A := by
    rw [div_le_iff₀ hL]
    linarith
  have h4 : 0 ≤ d / (4 * A ^ 2) := by positivity
  have h5 : c * (1 + (u + 1)) ≤ c * (3 * u) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h6 := (le_div_iff₀ hA).1 (show -(3 * c * u) ≤ P / A by linarith)
  have h7 : A ≤ u * A := le_mul_of_one_le_left hA.le hu
  linarith

lemma phi_abs {G : Scales} {v : ℝ → ℝ} (h : Standing G v) (q : ℝ) : phi v |q| = phi v q := by
  have h1 (q : ℝ) : values v (-q) = values v q := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨-p, by simp only [h.kappa_neg, neg_mul, mul_neg]⟩
    · rintro ⟨p, rfl⟩
      exact ⟨-p, by simp only [h.kappa_neg, neg_mul, mul_neg, neg_neg]⟩
  rcases abs_choice q with h2 | h2
  · rw [h2]
  · rw [h2, phi, h1, phi]

/-- **E:mix-45.** -/
theorem uniformCostLower (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v})
    (HD : UniformDisplacement.{v}) : UniformCostLower.{v} := by
  obtain ⟨C, t₂, hC, ht₂, H⟩ := uniformCostPieces HD
  obtain ⟨s₀, hs₀, HI⟩ := scale_inv HS
  obtain ⟨t₀, a, b, R, ht₀, ha, hab, hb, hR, HH⟩ := standing HS HP
  have hb0 : 0 < 1 - 2 * b := by linarith
  set m := (2 * R ^ 2) ^ (1 - 2 * b)⁻¹ with hm
  set c := C * (1 + Real.log 2) with hc
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le hC (by linarith [Real.log_nonneg one_le_two])
  set Q := 16 * c with hQ
  have hQ1 : 1 ≤ Q := by linarith
  set T := max (max s₀ t₂) (t₀ * m) with hT
  have hTs : s₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTt : t₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTm : t₀ * m ≤ T := le_max_right _ _
  have hT1 : 1 ≤ T := hs₀.trans hTs
  set L := max 1 (R * m ^ b * (2 * Q * R ^ 2) ^ (1 - 2 * b)⁻¹) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  refine ⟨L, 3 * c + 1, 2 * T, hL1, by linarith, by linarith, ?_⟩
  intro S _ X s B hs hB
  have h := HH S X
  set G := ages X t₀ a b R with hG
  have hmG : G.t₀ * m₀ G = t₀ * m := rfl
  have hs0 : 0 < s := by linarith
  have hBs : G.B s = B := scale_eq hs0 hB
  have hus : G.u s = B ^ 2 / s := by rw [u_eq, hBs]
  have hTG : G.t₀ ≤ T := first_le h (r := T) (hmG.le.trans hTm)
  obtain ⟨hbd, -⟩ := h.comparison_at (r := s) (hmG.le.trans (hTm.trans (by linarith)))
  rw [hus] at hbd
  refine ⟨fun q hq => values_bdd h hq hbd, fun t A e z u ht hA he hu => ?_⟩
  have ht0 : 0 < t := by linarith
  have hTt' : T ≤ t := by linarith
  have hAt : G.B t = A := scale_eq ht0 hA
  -- the covers of the starts, and the events
  have hcov (i : ℕ) (hi : T ≤ t / 2 ^ i) : ∃ F : Finset ℝ, F.card ≤ 2 ^ i + 1 ∧ ∀ y : ℝ,
      |y - z| ≤ A ^ 2 / 2 → ∃ c ∈ F, c ≤ y ∧ y ≤ c + G.B (t / 2 ^ i) ^ 2 := by
    have hr0 : 0 < t / 2 ^ i := by positivity
    have hBr := h.B_pos hr0
    have h1 := (h.physical.ratios (t / 2 ^ i) t (hTG.trans hi)
      (div_le_self ht0.le (one_le_pow₀ one_le_two))).2.2
    have h2 : t / (t / 2 ^ i) = 2 ^ i := by field_simp
    rw [hAt, h2] at h1
    refine starts_cover (by positivity) z (2 ^ i) ?_
    have h3 := pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hA.1) hBr.le) h1 2
    rw [Real.sq_sqrt (by positivity), div_pow, div_le_iff₀ (by positivity)] at h3
    exact_mod_cast h3
  choose! F hF hFc using hcov
  let E : ℕ → Set S := fun i => {ω | T ≤ t / 2 ^ i ∧
    ω ∉ paysPieces X e (t / 2 ^ i) (G.B (t / 2 ^ i)) c (u + 2 ^ i) (2 ^ i) (F i)}
  have hE (i : ℕ) : X.law.real (E i) ≤ Real.exp (-u) / 2 / 2 ^ i := by
    by_cases hi : T ≤ t / 2 ^ i
    · have h1 : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
      refine le_trans (measureReal_mono fun ω hω => hω.2) ((H S X (t / 2 ^ i) (G.B (t / 2 ^ i)) 2 e
        (u + 2 ^ i) (2 ^ i) (F i) (hTt.trans hi) (HI S X _ (hTs.trans hi)) one_le_two he
        (by linarith) Nat.one_le_two_pow ?_).trans (level_tail u i))
      have h2 : ((F i).card : ℝ) ≤ 2 ^ i + 1 := by exact_mod_cast hF i hi
      push_cast
      linarith
    · have h1 : E i = ∅ := eq_empty_of_forall_notMem fun ω hω => hi hω.1
      rw [h1, measureReal_empty]
      positivity
  refine le_trans (measureReal_mono ?_) (union_tail (Real.exp_pos (-u)).le hE)
  intro ω hω
  by_contra hn
  refine hω fun cs x y q hp hy hv => ?_
  have hgood (i : ℕ) (hi : T ≤ t / 2 ^ i) :
      |(x:ℝ) - y| / (4 * G.B (t / 2 ^ i) ^ 2) - c * (2 ^ i + (u + 2 ^ i)) ≤
        pathCost X t q / G.B (t / 2 ^ i) := by
    have h1 : ω ∈ paysPieces X e (t / 2 ^ i) (G.B (t / 2 ^ i)) c (u + 2 ^ i) (2 ^ i) (F i) := by
      by_contra h2
      exact hn (mem_iUnion.2 ⟨i, hi, h2⟩)
    have h3 : ((2 ^ i : ℕ) : ℝ) * (t / 2 ^ i) = t := by
      push_cast
      field_simp
    have h4 := pays_total (by positivity) h1 (by rwa [h3]) (hFc i hi y hy)
    rw [h3] at h4
    simpa using h4
  set w := |(x:ℝ) - y| / t with hw
  have hw0 : 0 ≤ w := by positivity
  have hφ : phi X.speed (((x:ℝ) - y) / t) = phi X.speed w := by
    rw [← phi_abs h, abs_div, abs_of_pos ht0]
  have hws : w ≤ G.u s := by
    rw [hw, div_le_iff₀ ht0, hus]
    refine hv.trans (mul_le_mul_of_nonneg_right ?_ ht0.le)
    exact div_le_div_of_nonneg_left (by positivity) hs0 (by linarith)
  have hwT : w ≤ G.u T := hws.trans (h.u_anti hTG (by linarith))
  have hcost (r : ℝ) (hr : T ≤ r) (hwr : w ≤ 2 * Q * G.u r) : r * phi X.speed w ≤ L * G.B r := by
    refine (cost_upto h (Q := 2 * Q) (by linarith) (hmG.le.trans hTm) hr hw0 hwT hwr).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (h.B_pos (by linarith)).le
  have hA0 : 0 < A := one_pos.trans_le hA.1
  have hL0 : 0 < L := by linarith
  rw [hφ]
  rcases le_or_gt (Q * G.u t) w with hlow | hlow
  · obtain ⟨i, hi, hi1, hi2⟩ := last_level h hQ1 hTG hs hTt' hws hlow
    have h1 := hgood i hi
    have h2 := hcost _ hi hi2
    have hr0 : 0 < t / 2 ^ i := by linarith
    have hBA : G.B (t / 2 ^ i) ≤ A :=
      hAt ▸ h.B_mono hr0 (div_le_self ht0.le (one_le_pow₀ one_le_two))
    have htr : 2 ^ i * (t / 2 ^ i) = t := by field_simp
    have h3 := high_level hc1 (one_le_pow₀ one_le_two) hr0 (h.B_pos hr0) hBA hu hL0
      (by rw [htr, hw]; field_simp) hi1 h1 h2
    rwa [htr] at h3
  · have h1 := hgood 0 (by simpa using hTt')
    simp only [pow_zero, div_one] at h1
    rw [hAt] at h1
    have hut := h.u_pos ht0
    have h2 := hcost t hTt' (hlow.le.trans (mul_le_mul_of_nonneg_right (by linarith) hut.le))
    rw [hAt] at h2
    exact low_level hc1 hA0 hu hL0 (abs_nonneg _) h1 h2

end TetrominoDeposition.Mix.PathCost
