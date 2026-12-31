/-
Le Chen. L:mix-ordinary, E:mix-54. The linear continuation of φ and its
supporting lines. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathCost.Dual
public import TetrominoDeposition.Shells.Dual.Proof

@[expose] public section
noncomputable section

open Set Topology

namespace TetrominoDeposition.Mix.PathCost

open Ages (Diagram)
open Shells.Dual (Standing phi values Phi)
open Shells.Dual.Standing (m₀ K)
open Shells.Variables (Scales kappa)

section Lines

variable {S : Scales} {v : ℝ → ℝ} (h : Standing S v) {l : ℝ} (hl : 0 ≤ l)
include h hl

lemma shape_convex : ConvexOn ℝ univ (Phi v l 1) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => h.Phi_le hl fun p hp => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (h.le_Phi hl (t := 1) (x := x) hp) ha
  have h2 := mul_le_mul_of_nonneg_left (h.le_Phi hl (t := 1) (x := y) hp) hb
  simp only [smul_eq_mul]
  linear_combination h1 + h2 + kappa v p * hab

/-- A line below Φ(1,·) near w is below it everywhere. -/
lemma line_global {w p : ℝ} (hp : ∀ᶠ w' in 𝓝 w, Phi v l 1 w + p * (w' - w) ≤ Phi v l 1 w')
    (w' : ℝ) : Phi v l 1 w + p * (w' - w) ≤ Phi v l 1 w' := by
  have hc : Filter.Tendsto (fun t : ℝ => w + t * (w' - w)) (𝓝[>] 0) (𝓝 w) := by
    have h1 : Continuous fun t : ℝ => w + t * (w' - w) := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0, ht1⟩ :=
    ((hc.eventually hp).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have h1 := (shape_convex h hl).2 (mem_univ w) (mem_univ w') (sub_nonneg.2 ht1.le) ht0.le
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h1
  rw [show (1 - t) * w + t * w' = w + t * (w' - w) by ring] at h1
  have h2 : t * (Phi v l 1 w + p * (w' - w)) ≤ t * Phi v l 1 w' := by
    linear_combination ht + h1
  exact le_of_mul_le_mul_left h2 ht0

lemma shape_lipschitz (s t x y : ℝ) :
    |Phi v l s x - Phi v l t y| ≤ kappa v l * |s - t| + l * |x - y| := by
  have key : ∀ s t x y : ℝ,
      Phi v l s x ≤ Phi v l t y + (kappa v l * |s - t| + l * |x - y|) := fun s t x y => by
    refine h.Phi_le hl fun p hp => ?_
    have h1 := h.le_Phi hl (t := t) (x := y) hp
    have h2 : p * (x - y) ≤ l * |x - y| := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hp) (abs_nonneg _)
    have h3 : (t - s) * kappa v p ≤ kappa v l * |s - t| := by
      rw [mul_comm, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h.kappa_nonneg p)).trans
        (mul_le_mul_of_nonneg_right (h.kappa_le_l hl hp) (abs_nonneg _))
    linarith
  rw [abs_sub_le_iff]
  refine ⟨by linarith [key s t x y], ?_⟩
  have := key t s y x
  rw [abs_sub_comm t s, abs_sub_comm y x] at this
  linarith

/-- The slope of a line that supports Φ(1,·) at a point within s of the origin is small against
Φ(1,w')/|w'| from B₀ s on. -/
lemma slope_half {q CP B₀ a w p s w' : ℝ}
    (hmax : ∀ p, p * q - kappa v p ≤ l * q - kappa v l)
    (hpow : phi v (3 / B₀ * (B₀ * s)) ≤ CP * (3 / B₀) ^ (1 + a) * phi v (B₀ * s))
    (hB₀ : 3 ≤ B₀) (hkey : CP * (3 / B₀) ^ (1 + a) * B₀ ≤ 1) (hCP : 0 < CP)
    (hp : ∀ x, Phi v l 1 w + p * (x - w) ≤ Phi v l 1 x)
    (hs : 0 < s) (hw : |w| ≤ s) (hsq : B₀ * s ≤ q) (hsw : B₀ * s ≤ |w'|) :
    |p| * |w'| ≤ Phi v l 1 w' / 2 := by
  have hB : 0 < B₀ := by linarith
  have h1 : 2 * s * |p| ≤ Phi v l 1 (3 * s) := by
    obtain ⟨d, hd, hpd⟩ : ∃ d : ℝ, |d| = 2 * s ∧ p * d = 2 * s * |p| := by
      rcases le_total 0 p with h0 | h0
      · exact ⟨2 * s, abs_of_pos (by linarith), by rw [abs_of_nonneg h0]; ring⟩
      · exact ⟨-(2 * s), by rw [abs_neg, abs_of_pos (by linarith)], by
          rw [abs_of_nonpos h0]; ring⟩
    have h2 := hp (w + d)
    have h3 : |w + d| ≤ |3 * s| := by
      rw [abs_of_pos (by linarith : 0 < 3 * s)]
      linarith [abs_add_le w d]
    have h4 := h.Phi_abs_mono hl h3 1
    have h5 := h.Phi_nonneg hl 1 w
    rw [add_sub_cancel_left, hpd] at h2
    linarith
  have hBs : 0 < B₀ * s := mul_pos hB hs
  have e3 : 3 / B₀ * (B₀ * s) = 3 * s := by field_simp
  have h3s : 3 * s ≤ B₀ * s := mul_le_mul_of_nonneg_right hB₀ hs.le
  rw [e3, (h.phi_eq_Phi hl hmax (x := 3 * s)
      (by rw [abs_of_pos (by linarith)]; linarith)).2,
    (h.phi_eq_Phi hl hmax (x := B₀ * s) (by rwa [abs_of_pos hBs])).2] at hpow
  have hq := h.Phi_quot hl hBs hsw
  rw [h.Phi_abs hl 1 w'] at hq
  set k := CP * (3 / B₀) ^ (1 + a)
  have hk : 0 ≤ k := by positivity
  have hY := h.Phi_nonneg hl 1 w'
  have h6 : 2 * s * (|p| * |w'|) ≤ s * Phi v l 1 w' := by
    calc 2 * s * (|p| * |w'|) = 2 * s * |p| * |w'| := by ring
      _ ≤ k * Phi v l 1 (B₀ * s) * |w'| :=
          mul_le_mul_of_nonneg_right (h1.trans hpow) (abs_nonneg _)
      _ = k * (|w'| * Phi v l 1 (B₀ * s)) := by ring
      _ ≤ k * (B₀ * s * Phi v l 1 w') := mul_le_mul_of_nonneg_left hq hk
      _ = k * B₀ * (s * Phi v l 1 w') := by ring
      _ ≤ 1 * (s * Phi v l 1 w') := mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = s * Phi v l 1 w' := one_mul _
  have h7 : s * (2 * (|p| * |w'|)) ≤ s * Phi v l 1 w' := by linarith
  linarith [le_of_mul_le_mul_left h7 hs]

/-- A line that supports Φ(1,·) at w, B₀ |w| < q, is at most half of it from B₀ |w| on. -/
lemma line_half {q CP B₀ a w p w' : ℝ}
    (hmax : ∀ p, p * q - kappa v p ≤ l * q - kappa v l)
    (hpow : ∀ x, 0 < x → x ≤ q →
      phi v (3 / B₀ * x) ≤ CP * (3 / B₀) ^ (1 + a) * phi v x)
    (hB₀ : 3 ≤ B₀) (hkey : CP * (3 / B₀) ^ (1 + a) * B₀ ≤ 1) (hCP : 0 < CP)
    (hp : ∀ x, Phi v l 1 w + p * (x - w) ≤ Phi v l 1 x)
    (hwq : B₀ * |w| < q) (hww : B₀ * |w| ≤ |w'|) :
    Phi v l 1 w + p * (w' - w) ≤ Phi v l 1 w' / 2 := by
  have hB : 0 < B₀ := by linarith
  have hY := h.Phi_nonneg hl 1 w'
  have h0 := hp 0
  rw [h.Phi_one_zero hl] at h0
  have h1 : Phi v l 1 w + p * (w' - w) ≤ p * w' := by linarith
  have h2 : p * w' ≤ |p| * |w'| := (le_abs_self _).trans (abs_mul p w').le
  rcases eq_or_ne w' 0 with rfl | hw'
  · linarith [mul_zero p]
  have hW : 0 < |w'| := abs_pos.2 hw'
  have hq0 : 0 < q := (mul_nonneg hB.le (abs_nonneg w)).trans_lt hwq
  have hs : 0 < min |w'| q / B₀ := div_pos (lt_min hW hq0) hB
  have e : B₀ * (min |w'| q / B₀) = min |w'| q := by field_simp
  have h3 := slope_half h hl (w := w) (p := p) (s := min |w'| q / B₀) (w' := w') hmax
    (hpow _ (mul_pos hB hs) (by rw [e]; exact min_le_right _ _)) hB₀ hkey hCP hp hs
    (by rw [le_div_iff₀ hB, mul_comm]; exact le_min hww hwq.le)
    (by rw [e]; exact min_le_right _ _) (by rw [e]; exact min_le_left _ _)
  linarith

end Lines

universe v

/-- **L:mix-ordinary**, from the scale and E:mix-43. -/
theorem uniformSupportLines (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) :
    UniformSupportLines.{v} := by
  obtain ⟨t₀, a, b, R, ht₀, ha, hab, hb, hR, H⟩ := standing HS HP
  have hR0 : 0 < R := one_pos.trans_le hR
  have hb0 : 0 < 1 - 2 * b := by linarith
  have he : 0 < (1 - 2 * b)⁻¹ := inv_pos.2 hb0
  have hm1 : 1 ≤ (2 * R ^ 2) ^ (1 - 2 * b)⁻¹ := Real.one_le_rpow (by nlinarith) he.le
  have hK : 0 < dualK b R := by unfold dualK; positivity
  have hCP : 0 < 2 * dualK b R ^ 2 * R := by positivity
  obtain ⟨hB₃, hkey⟩ := Shells.Dual.B₀_spec ha hCP
  set B₀ := max 3 ((2 * dualK b R ^ 2 * R * 3 ^ (1 + a)) ^ a⁻¹)
  have hB : 0 < B₀ := by linarith
  set C₁ := 2 * dualK b R ^ 2 * (R ^ 2) ^ (1 - 2 * b)⁻¹ with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set C := max (max 1 (dualK b R)) (max (2 * dualK b R) (C₁ * dualK b R))
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hCK : dualK b R ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC2 : 2 * dualK b R ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : C₁ * dualK b R ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  set m := max 1 ⌈(1 - 2 * b)⁻¹⌉₊
  have hm : (1 - 2 * b)⁻¹ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨B₀, C, t₀ * (2 * R ^ 2) ^ (1 - 2 * b)⁻¹, m, by linarith, hC1,
    one_le_mul_of_one_le_of_one_le ht₀ hm1, le_max_left _ _, fun S _ X r₀ B lam hr hA => ?_⟩
  intro Q Φ hlam
  have h := H S X
  have hr' : (ages X t₀ a b R).t₀ * m₀ (ages X t₀ a b R) ≤ r₀ := hr
  have hr0 : 0 < r₀ := h.t₀_pos.trans_le (first_le h hr')
  have hB0 : 0 < B := one_pos.trans_le hA.1
  have hBr : (ages X t₀ a b R).B r₀ = B := scale_eq hr0 hA
  have hu : (ages X t₀ a b R).u r₀ = Q := by rw [Shells.Dual.u_eq, hBr]
  obtain ⟨hbd, -, -, -, hsl⟩ := h.comparison_at hr'
  rw [hu] at hbd hsl
  rw [hBr] at hsl
  obtain ⟨hl0, hlK⟩ := hsl lam hlam
  have hl := hl0.le
  have hQ : 0 < Q := by positivity
  have hmax : ∀ p, p * Q - kappa X.speed p ≤ lam * Q - kappa X.speed lam := fun p =>
    (Shells.Dual.value_le_phi hbd p).trans hlam.ge
  have hcone : ∀ h' x : ℝ, 0 < h' → |x| ≤ Q * h' →
      BddAbove (values X.speed (x / h')) ∧ Φ h' x = h' * phi X.speed (x / h') := by
    intro h' x hh hx
    obtain ⟨h1, h2⟩ := h.phi_eq_Phi hl hmax (x := x / h')
      (by rw [abs_div, abs_of_pos hh]; exact (div_le_iff₀ hh).2 hx)
    exact ⟨h1, by rw [h2]; exact h.Phi_scale hl hh x⟩
  refine ⟨⟨hl0, hlK.trans (div_le_div_of_nonneg_right hCK hB0.le)⟩, hcone,
    fun x hx => h.Phi_outside hl hmax hx, h.Phi_at_zero hl, fun t x _ => h.Phi_nonneg hl t x,
    fun s t x _ hst => h.Phi_anti hl hst x, fun s t x y _ _ => shape_lipschitz h hl s t x y,
    fun w hw => ⟨?_, fun p hp w' => ?_⟩, ?_⟩
  · obtain ⟨p, hp, he⟩ := h.Phi_attained hl 1 w
    refine ⟨p, fun w' => ?_⟩
    have h1 := h.le_Phi hl (t := 1) (x := w') hp
    change Phi X.speed lam 1 w + p * (w' - w) ≤ Phi X.speed lam 1 w'
    rw [he]
    linarith
  · have hg := line_global h hl hp
    refine ⟨hg w', fun hw' => line_half h hl hmax (fun x hx hxQ => ?_) hB₃ hkey hCP hg hw hw'⟩
    exact phi_small h hr' hx (hxQ.trans hu.ge) (by positivity) ((div_le_one hB).2 hB₃)
  · intro t A ht hAt hAQ x
    have ht' : (ages X t₀ a b R).t₀ * m₀ (ages X t₀ a b R) ≤ t := ht
    have ht0 : 0 < t := h.t₀_pos.trans_le (first_le h ht')
    have hA0 : 0 < A := one_pos.trans_le hAt.1
    have hBt : (ages X t₀ a b R).B t = A := scale_eq ht0 hAt
    have hut : (ages X t₀ a b R).u t = A ^ 2 / t := by rw [Shells.Dual.u_eq, hBt]
    obtain ⟨hbt, hlo, hhi, -⟩ := h.comparison_at ht'
    rw [hut, hBt] at hlo hhi
    rw [hut] at hbt
    have hy : 0 < A ^ 2 / t := by positivity
    have hyQ : A ^ 2 / t ≤ Q := by
      refine le_trans ?_ hAQ.le
      exact le_mul_of_one_le_left hy.le (by linarith)
    have hx0 := abs_nonneg x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h1 := (h.phi_eq_Phi hl hmax (x := A ^ 2 / t) (by rwa [abs_of_pos hy])).2
      have hxy : A ^ 2 / t ≤ |x| / t := div_le_div_of_nonneg_right hx ht0.le
      have h2 := h.Phi_quot hl hy hxy
      rw [← h1] at h2
      have h3 : Φ t x = t * Phi X.speed lam 1 (|x| / t) := by
        change Phi X.speed lam t x = _
        rw [← h.Phi_abs hl t x]
        exact h.Phi_scale hl ht0 _
      have h4 : |x| / t * (A / (2 * dualK b R * t)) ≤
          A ^ 2 / t * Phi X.speed lam 1 (|x| / t) :=
        (mul_le_mul_of_nonneg_left hlo (div_nonneg hx0 ht0.le)).trans h2
      have h5 : A * (|x| / A ^ 2) ≤ 2 * dualK b R * Φ t x := by
        rw [h3]
        have h6 := mul_le_mul_of_nonneg_left h4
          (show 0 ≤ 2 * dualK b R * t ^ 2 / A ^ 2 by positivity)
        calc A * (|x| / A ^ 2)
            = 2 * dualK b R * t ^ 2 / A ^ 2 * (|x| / t * (A / (2 * dualK b R * t))) := by
              field_simp
          _ ≤ _ := h6
          _ = _ := by field_simp
      exact h5.trans (mul_le_mul_of_nonneg_right hC2 (h.Phi_nonneg hl t x))
    · have hxQ : |x| / t ≤ Q := by
        refine le_trans ?_ hx.le
        exact le_mul_of_one_le_left (div_nonneg hx0 ht0.le) (by linarith)
      have hsym : phi X.speed (x / t) = phi X.speed (|x| / t) := by
        rw [(h.phi_eq_Phi hl hmax (x := x / t) (by rwa [abs_div, abs_of_pos ht0])).2,
          (h.phi_eq_Phi hl hmax (x := |x| / t)
            (by rwa [abs_of_nonneg (div_nonneg hx0 ht0.le)])).2,
          ← h.Phi_abs hl 1 (x / t), abs_div, abs_of_pos ht0]
      have hz : 0 ≤ |x| / A ^ 2 := by positivity
      have hone : 1 ≤ (1 + |x| / A ^ 2) ^ m := one_le_pow₀ (by linarith)
      rw [hsym]
      rcases le_total |x| (A ^ 2) with hxA | hxA
      · have h1 := (h.phi_mono (div_nonneg hx0 ht0.le)
          (div_le_div_of_nonneg_right hxA ht0.le) hbt).2.trans hhi
        calc t * phi X.speed (|x| / t) ≤ t * (dualK b R * A / t) :=
              mul_le_mul_of_nonneg_left h1 ht0.le
          _ = dualK b R * A * 1 := by field_simp
          _ ≤ C * A * (1 + |x| / A ^ 2) ^ m := by gcongr
      · have hj : 1 ≤ |x| / A ^ 2 := (one_le_div (by positivity)).2 hxA
        have e : |x| / A ^ 2 * (A ^ 2 / t) = |x| / t := by field_simp
        have h1 := phi_large h hr' hj hy (by rw [e]; exact hxQ.trans hu.ge)
        rw [e] at h1
        have h2 : (|x| / A ^ 2) ^ (1 - 2 * b)⁻¹ ≤ (1 + |x| / A ^ 2) ^ m := by
          rw [← Real.rpow_natCast _ m]
          have h3 : |x| / A ^ 2 ≤ 1 + |x| / A ^ 2 := by linarith
          exact (Real.rpow_le_rpow_of_exponent_le hj hm).trans
            (Real.rpow_le_rpow hz h3 (Nat.cast_nonneg m))
        calc t * phi X.speed (|x| / t)
            ≤ t * (C₁ * (|x| / A ^ 2) ^ (1 - 2 * b)⁻¹ * (dualK b R * A / t)) := by
              refine mul_le_mul_of_nonneg_left (h1.trans ?_) ht0.le
              exact mul_le_mul_of_nonneg_left hhi (by positivity)
          _ = C₁ * dualK b R * A * (|x| / A ^ 2) ^ (1 - 2 * b)⁻¹ := by field_simp
          _ ≤ C * A * (1 + |x| / A ^ 2) ^ m := by gcongr

/-- The supply of the deterministic part of C3. -/
theorem dualCostSupply : DualCostSupply.{v} :=
  fun HS HP => ⟨uniformDualCost HS HP, uniformSupportLines HS HP⟩

end TetrominoDeposition.Mix.PathCost
