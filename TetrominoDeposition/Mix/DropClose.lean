/-
Le Chen. Proof: L:mix-n-41 and E:mix-43. All tolerances and the first age
are chosen before the space and the fraction. If the ratio A²/s lost less than the factor 1 -
δ over one factor J, then L:mix-n-39 would give one age at which the loss of step 3 is
impossible. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SavingIterate
public import TetrominoDeposition.Mix.DropConfine
public import TetrominoDeposition.Mix.DropLoss
import TetrominoDeposition.Cell.PhysicalConfinement.Cutoff
import TetrominoDeposition.Cell.PhysicalStrictDrop.Geometric
import TetrominoDeposition.Cell.PhysicalStrictDrop.Prices
import TetrominoDeposition.Cell.PhysicalStrictDrop.Reader
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Drop

open Graphical Cell
open Ages (Diagram)
open Excess
open Saving (UniformDrop saving_of_drop)
open Cell.PhysicalExcess (gridCount)
open Cell.PhysicalConfinement (small_tail small_mesh)
open Cell.PhysicalStrictDrop (choose_change choose_price choose_tolerance reader_exists)

universe v

/-- The ratio of the squared scales at the ages t and t/m, inside a flat interval. -/
lemma piece_width {S : Type*} [MeasurableSpace S] {X : Diagram S} {t s A a δ ζ K : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (ht : t = m * s) (hA : IsScale X t A) (ha : IsScale X s a) (hδ : 0 < δ)
    (hδζ : δ ≤ ζ / 32) (hζ : ζ ≤ 1 / 16) (hK : 1 ≤ K) (hmK : (m:ℝ) ≤ K)
    (h : SlowAt X t A K δ) :
    1 / (m:ℝ) ≤ a^2 / A^2 ∧ a^2 / A^2 ≤ (1+ζ/16)/(m:ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hA0 := scale_pos hA
  have hs0 := age_pos ha
  have ht0 := age_pos hA
  have hst : s ≤ t := by rw [ht]; exact le_mul_of_one_le_left hs0.le hm'
  constructor
  · have h₁ := ratio_anti ha hA (scale_mono ha hA hst)
    rw [div_le_div_iff₀ ht0 hs0, ht] at h₁
    rw [div_le_div_iff₀ hm0 (by positivity)]
    refine le_of_mul_le_mul_right ?_ hs0
    linarith
  · have hr : 1 / (m:ℝ) * t = s := by rw [ht]; field_simp
    have h₁ := (h.1 (1 / m) a (one_div_le_one_div_of_le hm0 hmK)
      ((div_le_self zero_le_one hm').trans hK) (hr.symm ▸ ha)).2
    have h₂ : 1 / (1 - δ) ≤ 1 + ζ/16 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h₃ : a^2 / (1 / (m:ℝ) * A^2) = a^2 / A^2 * m := by field_simp
    rw [h₃] at h₁
    exact (le_div_iff₀ hm0).2 (h₁.trans h₂)

/-- Steps 2 and 3 at one selected age t = m s, for one diagram. -/
theorem age_absurd {S : Type*} [MeasurableSpace S] {X : Diagram S}
    {t s A a₁ a₀ c F σ M ζ θ δ C C₂ C₄ p l r L e ε a W W' D ξ η : ℝ} {m : ℕ}
    (hA : IsScale X t A) (ha₁ : IsScale X s a₁) (hs : 1 ≤ s) (hm : 1 ≤ m) (ht : t = m * s)
    (hT : MotionBound X t A a₀ c F σ) (hS : MotionBound X s a₁ a₀ c F σ)
    (hstrip : StripMoment X t A ζ M θ δ C) (hlow : RangeMoment X t A (θ/2) (2*(p+l)) C₂)
    (hhigh : RangeMoment X t A (2*θ) (p+l) C₄)
    (ha₀ : 0 < a₀) (hc : 0 < c) (hζ : 0 < ζ) (hζ' : ζ < 1/8) (hC : 0 < C) (hC₂ : 0 < C₂)
    (hC₄ : 0 < C₄) (hθ : 0 < θ) (hδ : 0 < δ) (hδ' : δ < 1) (hl : 0 < l) (hr : 0 < r) (hr' : r < 1)
    (hrate : PhysicalStrictDrop.rate θ δ l ζ = ENNReal.ofReal r) (hp : 1 < p) (hlp : l < p)
    (hL : 0 < L) (he : 0 < e) (ha : 0 < a) (hW : 0 < W) (hW' : 0 < W')
    (h₁ : Real.exp (-(θ * (p-l) * (ζ/4))) * C ≤ δ/8)
    (h₂ : Real.exp (-(θ * L / 2)) * C₂ ≤ δ/8)
    (h₃ : Real.exp (θ * (p+l) * e) * (1-δ) ≤ 1-δ + δ/8)
    (h₄ : a * C₄ + (1/a) * ε ≤ δ/8)
    (hD : D = 1 + (W+L)/c) (hz : 1 / (m:ℝ) ≤ ζ) (hsmall : ((W+L)/c) * (2 / (m:ℝ)) ^ a₀ ≤ ζ)
    (hξ : ξ = min e (ζ/8)) (hηε : η ≤ ε/4) (hηm : m * η ≤ ε/4)
    (hWε : F * Real.exp (-(σ * W)) ≤ ε/4)
    (hWη : (gridCount (m*D) 4 : ℝ) * (F * Real.exp (-(σ * W'))) ≤ η)
    (hwlo : 1 / (m:ℝ) ≤ a₁^2 / A^2) (hwhi : a₁^2 / A^2 ≤ (1+ζ/16)/(m:ℝ))
    (hprob₀ : ∀ e z : ℝ, 0 ≤ e → X.law.real (excessOn X e t A (m*(L+W')) (m*D) ξ z) ≤ η)
    (hprob₁ : ∀ e z : ℝ, 0 ≤ e → X.law.real (excessOn X e s a₁ (m*(L+W')) (m*D) ξ z) ≤ η)
    (hwide : 1/ζ ≤ A) : False := by
  have hA0 := scale_pos hA
  have ht0 := age_pos hA
  have hd := X.d_pos
  have hwide' : 1 ≤ ζ * A^2 := by
    have h₆ : 1 ≤ ζ * A := by rwa [div_le_iff₀' hζ] at hwide
    calc 1 ≤ ζ * A := h₆
      _ ≤ ζ * A^2 := mul_le_mul_of_nonneg_left (by nlinarith [hA.1]) hζ.le
  obtain ⟨G, hG⟩ := reader_exists (X.physical t) (flatSpeed X) A ζ (p / X.d) (l / X.d) hA0 hwide'
    (div_pos hl hd)
  refine loss_absurd (θ := θ) (δ := δ) hA ht0 hζ hl hp.le hθ hr hr' hrate hG ?_
  refine loss_of_moments (M := M) ht0 hA0 hζ hζ' hl hlp hθ hδ hδ' he hC hC₂ hC₄ ha hG h₁ h₂ h₃ h₄
    hstrip hlow hhigh fun w z => ?_
  obtain ⟨E, hE, hP, hgood⟩ := confine (e := e) hT hS hs hm ht hA0 (scale_pos ha₁) ha₀ hc hL hW
    hW' hD hζ hζ' hz hsmall hξ hwlo hwhi hWε hWη hprob₀ hprob₁ w z
  exact ⟨E, hE, hP.trans (by linarith), hgood⟩

/-- The first clause of E:mix-n-41-1. -/
theorem uniformDrop (hscale : UniformScale.{v}) (hmotion : UniformMotion.{v})
    (hmoments : UniformMotionMoments.{v}) (hstrip : UniformStripLoss.{v})
    (hexcess : UniformExcess.{v}) : UniformDrop.{v} := by
  obtain ⟨c₀, q₀, s₀, hc₀, hq₀, hs₀, hscale⟩ := hscale
  obtain ⟨a₀, c, F, σ, t₀, ha₀, _, hc, hF, hσ, ht₀, hmotion⟩ := hmotion
  obtain ⟨M, ζ, C, t₁, _, hζ, hζ', hC, ht₁, hstrip⟩ := hstrip
  obtain ⟨θ, δ, hθ, hδ, hδ', hstrip⟩ := hstrip M le_rfl
  -- step 1: the prices
  obtain ⟨l, r, hl, hr, hr', hrate⟩ := choose_change hθ hδ hδ' hζ
  obtain ⟨p, hp, hlp, h₁⟩ := choose_price (C := C) hθ hδ hζ hl
  have hp0 : 0 < p := by linarith
  obtain ⟨C₂, T₂, hC₂, _, hlow⟩ := hmoments (θ/2) (2*(p+l)) (by positivity) (by positivity)
  obtain ⟨C₄, T₄, hC₄, _, hhigh⟩ := hmoments (2*θ) (p+l) (by positivity) (by positivity)
  obtain ⟨L, e, ε, a, hL, he, hε, ha, h₂, h₃, h₄⟩ :=
    choose_tolerance (C₂ := C₂) hθ hδ hδ' hp0 hl hC₄
  -- step 2: the finite tests
  obtain ⟨W, hW, hWε⟩ := small_tail (C := F) hσ (show 0 < ε/4 by positivity)
  obtain ⟨d, hz, hsmall⟩ := small_mesh (A := W) (L := L) (c := c) ha₀ hζ
  obtain ⟨m, hm, hmd⟩ : ∃ m : ℕ, 1 ≤ m ∧ (m:ℝ) = 4^d :=
    ⟨4^d, one_le_pow₀ (by decide : 1 ≤ (4:ℕ)), by simp⟩
  rw [← hmd] at hz hsmall
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + (W+L)/c := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨η, hη, hη1, hηε, hηm⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε/4 ∧ m * η ≤ ε/4 := by
    refine ⟨min 1 (ε/4/m), lt_min one_pos (by positivity), min_le_left _ _,
      (min_le_right _ _).trans (div_le_self (by positivity) hm'), ?_⟩
    calc _ ≤ (m:ℝ) * (ε/4/m) := mul_le_mul_of_nonneg_left (min_le_right _ _) hm0.le
      _ = _ := mul_div_cancel₀ _ hm0.ne'
  obtain ⟨W', hW', hWη⟩ := small_tail (C := (gridCount (m*D) 4 : ℝ) * F) hσ hη
  rw [mul_assoc] at hWη
  have hW0' : 0 < W' := by linarith
  obtain ⟨K, hK, hmK⟩ : ∃ K : ℝ, 2 ≤ K ∧ (m:ℝ) ≤ K := ⟨max 2 m, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = min e (ζ/8) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := hξ ▸ lt_min he (by positivity)
  have hξ1 : ξ ≤ 1 := hξ ▸ (min_le_right _ _).trans (by linarith)
  obtain ⟨S₀, J, δ₀, hS₀, hJ, hδ₀, hδη, hexcess⟩ := hexcess (m*D) (m*(L+W')) ξ η K d
    (by positivity) (by positivity) hξ0 hξ1 hη hη1 hK
  obtain ⟨κ, hκ, hκδ, hκζ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ δ₀ ∧ κ ≤ ζ/32 :=
    ⟨min δ₀ (ζ/32), lt_min hδ₀ (by positivity), min_le_left _ _, min_le_right _ _⟩
  -- the first age
  obtain ⟨T₅, hT₅⟩ := (((tendsto_rpow_atTop hq₀).const_mul_atTop hc₀).eventually_ge_atTop
    (1/ζ)).exists_forall_of_atTop
  obtain ⟨T, hT₁, g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ : ∃ T : ℝ, 1 ≤ T ∧ S₀ ≤ T ∧ s₀ ≤ T ∧ t₀ ≤ T ∧
      t₁ ≤ T ∧ T₂ ≤ T ∧ T₄ ≤ T ∧ T₅ ≤ T :=
    ⟨max (max (max 1 S₀) (max s₀ t₀)) (max (max t₁ T₂) (max T₄ T₅)), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨T, J, 1 - κ, hT₁, hJ, by linarith, by linarith, ?_⟩
  intro S _ X s A B hs hA hB
  by_contra hno
  have hs0 : 0 < s := by linarith
  obtain ⟨T', hT'⟩ := hexcess S X κ s A B hκ hκδ (g₁.trans hs) hA hB (not_le.1 hno).le
  obtain ⟨hlo₀, -, hsel₀⟩ := hT' 0 (Nat.zero_le d)
  obtain ⟨hlo₁, -, hsel₁⟩ := hT' d le_rfl
  obtain ⟨t, htT⟩ : ∃ t, t = T' / 4^0 := ⟨_, rfl⟩
  obtain ⟨s', hsT⟩ : ∃ s', s' = T' / 4^d := ⟨_, rfl⟩
  rw [← htT] at hlo₀ hsel₀
  rw [← hsT] at hlo₁ hsel₁
  have hts : t = m * s' := by
    rw [htT, hsT, hmd, pow_zero, div_one, mul_div_cancel₀ _ (by positivity)]
  have hsK : s ≤ 2 * K^2 * s := le_mul_of_one_le_left hs0.le (by nlinarith)
  have hTt : T ≤ t := hs.trans (hsK.trans hlo₀)
  have hTs : T ≤ s' := hs.trans (hsK.trans hlo₁)
  obtain ⟨A₁, hA₁⟩ := (hscale S X t (g₂.trans hTt)).1.exists
  obtain ⟨a₁, ha₁⟩ := (hscale S X s' (g₂.trans hTs)).1.exists
  obtain ⟨hprob₀, hslow⟩ := hsel₀ A₁ hA₁
  obtain ⟨hprob₁, -⟩ := hsel₁ a₁ ha₁
  obtain ⟨hwlo, hwhi⟩ := piece_width hm hts hA₁ ha₁ hκ hκζ hζ' (by linarith) hmK hslow
  exact age_absurd hA₁ ha₁ (hT₁.trans hTs) hm hts (hmotion S X t A₁ (g₃.trans hTt) hA₁)
    (hmotion S X s' a₁ (g₃.trans hTs) ha₁)
    (hstrip ζ hζ le_rfl S X t A₁ (g₄.trans hTt) hA₁) (hlow S X t A₁ (g₅.trans hTt) hA₁)
    (hhigh S X t A₁ (g₆.trans hTt) hA₁) ha₀ hc hζ (by linarith) hC hC₂ hC₄ hθ hδ hδ' hl hr hr'
    hrate hp hlp hL he ha hW0 hW0' h₁ h₂ h₃ h₄ hD hz hsmall hξ hηε hηm hWε hWη hwlo hwhi
    hprob₀ hprob₁
    ((hT₅ t (g₇.trans hTt)).trans ((hscale S X t (g₂.trans hTt)).2 A₁ hA₁).1)

/-- **L:mix-n-41** and **E:mix-43.** -/
theorem powerSavingSupply : PowerSavingSupply.{v} :=
  fun hscale hdev hratio hmotion hmoments hstrip hexcess =>
    saving_of_drop hscale hdev hratio (uniformDrop hscale hmotion hmoments hstrip hexcess)

end TetrominoDeposition.Mix.Drop
