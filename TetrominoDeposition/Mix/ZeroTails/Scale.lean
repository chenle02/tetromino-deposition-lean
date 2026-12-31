/-
Le Chen. Proof of `ZeroTails`, step 4: the scale D(T) of a mean size that grows at
most like s^{5/8}. Continuity in s is not used.
-/
module

public import TetrominoDeposition.Speed.AffineTimesTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Filter Set Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Speed

/-- Growth of a mean size: at most B σ^{5/8} at all durations up to σ ≥ 1. -/
def Growth (B : ℝ) (m : ℝ → ℝ) : Prop :=
  ∀ s, 0 ≤ s → 0 ≤ m s ∧ ∀ σ, 1 ≤ σ → s ≤ σ → m s ≤ B * σ ^ ((5 : ℝ) / 8)

variable {m : ℝ → ℝ} {B : ℝ}

lemma growth_nonneg (h : Growth B m) : 0 ≤ B := by
  have := h 0 le_rfl
  simpa using this.1.trans (this.2 1 le_rfl zero_le_one)

lemma rec_bdd (h : Growth B m) {s : ℝ} : BddAbove (m '' Icc 0 s) := by
  refine ⟨B * (max s 1) ^ ((5 : ℝ) / 8),?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact (h j hj.1).2 _ (le_max_right _ _) (hj.2.trans (le_max_left _ _))

lemma rec_ge (h : Growth B m) {s j : ℝ} (h0 : 0 ≤ j) (hj : j ≤ s) : 1 + m j ≤ recordSize m s := by
  unfold recordSize
  linarith [le_csSup (rec_bdd h) (mem_image_of_mem m (show j ∈ Icc 0 s from ⟨h0,hj⟩))]

lemma rec_le (h : Growth B m) {s : ℝ} (hs : 1 ≤ s) :
    recordSize m s ≤ (1 + B) * s ^ ((5 : ℝ) / 8) := by
  have a : sSup (m '' Icc 0 s) ≤ B * s ^ ((5 : ℝ) / 8) := by
    refine csSup_le ⟨m 0,mem_image_of_mem m ⟨le_rfl,by linarith⟩⟩ ?_
    rintro _ ⟨j,hj,rfl⟩
    exact (h j hj.1).2 s hs hj.2
  have b : 1 ≤ s ^ ((5 : ℝ) / 8) := Real.one_le_rpow hs (by norm_num)
  unfold recordSize
  linarith

lemma rec_pos (h : Growth B m) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ recordSize m s := by
  linarith [rec_ge h le_rfl hs, (h 0 le_rfl).1]

lemma term_le (h : Growth B m) {T s : ℝ} (hT : 1 ≤ T) (hs : T ≤ s) :
    (T / s) ^ ((3 : ℝ) / 4) * recordSize m s ≤ (1 + B) * T ^ ((5 : ℝ) / 8) := by
  have hs0 : 0 < s := by linarith
  have q0 : 0 < T / s := div_pos (by linarith) hs0
  have q1 : T / s ≤ 1 := (div_le_one hs0).mpr hs
  have := growth_nonneg h
  calc _ ≤ (T / s) ^ ((5 : ℝ) / 8) * ((1 + B) * s ^ ((5 : ℝ) / 8)) := by
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge q0 q1 (by norm_num))
          (rec_le h (hT.trans hs)) (rec_pos h hs0.le) (by positivity)
    _ = (1 + B) * ((T / s) * s) ^ ((5 : ℝ) / 8) := by
        rw [Real.mul_rpow q0.le hs0.le]; ring
    _ = _ := by rw [div_mul_cancel₀ _ hs0.ne']

lemma scale_bdd (h : Growth B m) {T : ℝ} (hT : 1 ≤ T) :
    BddAbove ((fun s => (T / s) ^ ((3 : ℝ) / 4) * recordSize m s) '' Ici T) :=
  ⟨_,by rintro _ ⟨s,hs,rfl⟩; exact term_le h hT hs⟩

/-- The scale bounds the size at every duration up to T. -/
theorem scale_ge (h : Growth B m) {T s : ℝ} (hT : 1 ≤ T) (h0 : 0 ≤ s) (hs : s ≤ T) :
    1 + m s ≤ horizonScale m T := by
  refine (rec_ge h h0 hs).trans ?_
  have := le_csSup (scale_bdd h hT) (mem_image_of_mem _ (show T ∈ Ici T from le_rfl))
  rwa [div_self (by linarith), Real.one_rpow, one_mul] at this

theorem scale_one (h : Growth B m) {T : ℝ} (hT : 1 ≤ T) : 1 ≤ horizonScale m T := by
  linarith [scale_ge h hT le_rfl (by linarith), (h 0 le_rfl).1]

theorem scale_le (h : Growth B m) {T : ℝ} (hT : 1 ≤ T) :
    horizonScale m T ≤ (1 + B) * T ^ ((5 : ℝ) / 8) :=
  csSup_le ⟨_,mem_image_of_mem _ (show T ∈ Ici T from le_rfl)⟩
    (by rintro _ ⟨s,hs,rfl⟩; exact term_le h hT hs)

theorem scale_double (h : Growth B m) {T : ℝ} (hT : 1 ≤ T) :
    horizonScale m (2 * T) ≤ 2 * horizonScale m T := by
  refine csSup_le ⟨_,mem_image_of_mem _ (show 2 * T ∈ Ici (2 * T) from le_rfl)⟩ ?_
  rintro _ ⟨s,hs,rfl⟩
  have hs' : T ≤ s := le_trans (by linarith) (mem_Ici.mp hs)
  have a := le_csSup (scale_bdd h hT) (mem_image_of_mem _ (show s ∈ Ici T from hs'))
  dsimp only at a ⊢
  have b : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show (3 : ℝ) / 4 ≤ 1 by norm_num)
  have c : 0 ≤ (T / s) ^ ((3 : ℝ) / 4) * recordSize m s :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
      (rec_pos h (by linarith))
  rw [mul_div_assoc, Real.mul_rpow (by norm_num) (div_nonneg (by linarith) (by linarith)),
    mul_assoc]
  exact mul_le_mul b a c (by norm_num)

/-- √(σ log(2+σ)) is at most a constant times σ^{5/8}. -/
lemma root_log : ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, 1 ≤ σ →
    √(σ * Real.log (2 + σ)) ≤ K * σ ^ ((5 : ℝ) / 8) := by
  refine ⟨√12,by positivity,fun σ hσ => ?_⟩
  have h0 : 0 < σ := by linarith
  have h1 : Real.log (2 + σ) ≤ 12 * σ ^ ((1 : ℝ) / 4) := by
    have a := Real.log_le_rpow_div (show 0 ≤ 2 + σ by linarith) (show (0 : ℝ) < 1 / 4 by norm_num)
    have b : (2 + σ) ^ ((1 : ℝ) / 4) ≤ 3 * σ ^ ((1 : ℝ) / 4) := by
      calc _ ≤ (3 * σ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 3 ^ ((1 : ℝ) / 4) * σ ^ ((1 : ℝ) / 4) := Real.mul_rpow (by norm_num) h0.le
        _ ≤ 3 * σ ^ ((1 : ℝ) / 4) := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (x := 3) (by norm_num)
            (show (1 : ℝ) / 4 ≤ 1 by norm_num)
    linarith
  have h2 : σ * Real.log (2 + σ) ≤ 12 * (σ ^ ((5 : ℝ) / 8)) ^ 2 := by
    have e : (σ ^ ((5 : ℝ) / 8)) ^ 2 = σ * σ ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
      nth_rw 2 [← Real.rpow_one σ]
      rw [← Real.rpow_add h0]; norm_num
    rw [e]
    calc _ ≤ σ * (12 * σ ^ ((1 : ℝ) / 4)) := by gcongr
      _ = _ := by ring
  calc _ ≤ √(12 * (σ ^ ((5 : ℝ) / 8)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]

end TetrominoDeposition.Mix.ZeroTails
