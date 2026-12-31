/-
Le Chen. Unit (iii) AffineTails: bounds for D = horizonScale (affineMean) and
a = recordSize (affineMean), applying the unit (iv) lemmas with the proved
m-properties from MeanSize.
-/
module

public import TetrominoDeposition.Speed.AffineTails.MeanSize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

universe u

/-- Model-independent Lipschitz constant from `affineMean_abs_sub_le`. -/
def lipConst (α : unitInterval) (u : ℝ) : ℝ :=
  gainBound α |u| + 96 * Real.exp 1 * (1 + |u|)

lemma lipConst_pos {α : unitInterval} (_hα : 0 < (α : ℝ)) (u : ℝ) : 0 < lipConst α u := by
  have hG1 := gainBound_ge α (abs_nonneg u)
  unfold lipConst
  have hpos : (0 : ℝ) ≤ 96 * Real.exp 1 * (1 + |u|) := by positivity
  linarith

/-- One `A ≥ 1` (depending on α and u only) bounds `m`, `a` and `D` powers. -/
lemma size_bound_const {α : unitInterval} (hα : 0 < (α : ℝ)) (u : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S : Type u) [MeasurableSpace S] (P : Measure S)
      [IsProbabilityMeasure P] (N : S → Counts) (B : S → Bits) (_h : MarkedClocks α P N B),
      (∀ j : ℝ, j ∈ Set.Icc (0 : ℝ) 1 → affineMean P N B u j ≤ A - 1) ∧
      (∀ j : ℝ, (1 : ℝ) ≤ j → affineMean P N B u j ≤ (A - 1) * j ^ ((5 : ℝ) / 8)) ∧
      (∀ s : ℝ, (1 : ℝ) ≤ s → recordSize (affineMean P N B u) s ≤ A * s ^ ((5 : ℝ) / 8)) ∧
      (∀ T : ℝ, (1 : ℝ) ≤ T → horizonScale (affineMean P N B u) T ≤ A * T ^ ((5 : ℝ) / 8)) := by
  obtain ⟨C₀, hC₀, hC⟩ := scoreError_l1_uniform hα u
  have hLpos : 0 < lipConst α u := lipConst_pos hα u
  refine ⟨1 + (C₀ + lipConst α u) + C₀, by linarith, ?_⟩
  intro S _ P _ N B h
  have hCmod := hC S P N B h
  have hm_le : ∀ j : ℝ, (1 : ℝ) ≤ j → affineMean P N B u j ≤ C₀ * j ^ ((5 : ℝ) / 8) :=
    fun j hj => affineMean_le_rpow_of_l1 u C₀ hCmod hj
  have hsmall : ∀ j : ℝ, j ∈ Set.Icc (0 : ℝ) 1 →
      affineMean P N B u j ≤ C₀ + lipConst α u := by
    intro j hj
    have h1 : affineMean P N B u 1 ≤ C₀ := by
      have h := hm_le 1 le_rfl
      rwa [Real.one_rpow, mul_one] at h
    have h2 := affineMean_abs_sub_le hα h u j hj.1 1 (by norm_num)
    have habs : |j - 1| = 1 - j := by
      rw [abs_of_nonpos (sub_nonpos.mpr hj.2)]
      ring
    rw [habs] at h2
    have h2' : |affineMean P N B u j - affineMean P N B u 1| ≤ lipConst α u * (1 - j) := h2
    clear h2
    have habsle := le_abs_self (affineMean P N B u j - affineMean P N B u 1)
    have h3 : lipConst α u * (1 - j) ≤ lipConst α u * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hj.1]) hLpos.le
    linarith
  have hAmj : ∀ j : ℝ, (1 : ℝ) ≤ j →
      affineMean P N B u j ≤ ((1 + (C₀ + lipConst α u) + C₀) - 1) * j ^ ((5 : ℝ) / 8) := by
    intro j hj
    refine (hm_le j hj).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _))
    linarith
  have hspow_ge1 : ∀ s : ℝ, (1 : ℝ) ≤ s → (1 : ℝ) ≤ s ^ ((5 : ℝ) / 8) :=
    fun s hs => Real.one_le_rpow hs (by norm_num)
  have hrec : ∀ s : ℝ, (1 : ℝ) ≤ s →
      recordSize (affineMean P N B u) s ≤ (1 + (C₀ + lipConst α u) + C₀) * s ^ ((5 : ℝ) / 8) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := le_trans zero_le_one hs
    apply recordSize_le hs0
    intro j hj
    have hsp1 := hspow_ge1 s hs
    by_cases hj1 : j ≤ 1
    · have hmj := hsmall j ⟨hj.1, hj1⟩
      have hAle : 1 + (C₀ + lipConst α u) + C₀ ≤
          (1 + (C₀ + lipConst α u) + C₀) * s ^ ((5 : ℝ) / 8) :=
        calc 1 + (C₀ + lipConst α u) + C₀ = (1 + (C₀ + lipConst α u) + C₀) * 1 := (mul_one _).symm
          _ ≤ (1 + (C₀ + lipConst α u) + C₀) * s ^ ((5 : ℝ) / 8) :=
              mul_le_mul_of_nonneg_left hsp1 (by linarith)
      linarith
    · have hmj := hAmj j (le_of_lt (lt_of_not_ge hj1))
      have hrp : j ^ ((5 : ℝ) / 8) ≤ s ^ ((5 : ℝ) / 8) :=
        Real.rpow_le_rpow (by linarith) hj.2 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hrp
        (show (0 : ℝ) ≤ (1 + (C₀ + lipConst α u) + C₀) - 1 by linarith)
      have heq : (1 + (C₀ + lipConst α u) + C₀) * s ^ ((5 : ℝ) / 8) =
          ((1 + (C₀ + lipConst α u) + C₀) - 1) * s ^ ((5 : ℝ) / 8) + s ^ ((5 : ℝ) / 8) := by
        ring
      linarith
  refine ⟨fun j hj => by linarith [hsmall j hj], hAmj, hrec, ?_⟩
  · intro T hT
    have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
    apply horizon_le
    intro s hs
    have hs1 : (1 : ℝ) ≤ s := hT.trans hs
    have hs0 : (0 : ℝ) < s := lt_of_lt_of_le one_pos hs1
    have ha := hrec s hs1
    have h1 : (T / s) ^ ((3 : ℝ) / 4) * recordSize (affineMean P N B u) s ≤
        (T / s) ^ ((3 : ℝ) / 4) * ((1 + (C₀ + lipConst α u) + C₀) * s ^ ((5 : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg (div_nonneg hT0.le hs0.le) _)
    have e1 : (T / s) ^ ((3 : ℝ) / 4) * ((1 + (C₀ + lipConst α u) + C₀) * s ^ ((5 : ℝ) / 8)) =
        ((1 + (C₀ + lipConst α u) + C₀) * T ^ ((3 : ℝ) / 4)) *
          (s ^ ((5 : ℝ) / 8) / s ^ ((3 : ℝ) / 4)) := by
      rw [Real.div_rpow hT0.le hs0.le]
      ring
    have e2 : s ^ ((5 : ℝ) / 8) / s ^ ((3 : ℝ) / 4) = s ^ (-((1 : ℝ) / 8)) := by
      rw [← Real.rpow_sub hs0]
      norm_num
    have hst : s ^ (-((1 : ℝ) / 8)) ≤ T ^ (-((1 : ℝ) / 8)) :=
      Real.rpow_le_rpow_of_nonpos hT0 hs (by norm_num)
    have hfac : (0 : ℝ) ≤ (1 + (C₀ + lipConst α u) + C₀) * T ^ ((3 : ℝ) / 4) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hT0.le _)
    have hmul2 := mul_le_mul_of_nonneg_left hst hfac
    have e3 : ((1 + (C₀ + lipConst α u) + C₀) * T ^ ((3 : ℝ) / 4)) *
        T ^ (-((1 : ℝ) / 8)) = (1 + (C₀ + lipConst α u) + C₀) * T ^ ((5 : ℝ) / 8) := by
      rw [mul_assoc, ← Real.rpow_add hT0]
      norm_num
    calc (T / s) ^ ((3 : ℝ) / 4) * recordSize (affineMean P N B u) s
        ≤ (T / s) ^ ((3 : ℝ) / 4) *
          ((1 + (C₀ + lipConst α u) + C₀) * s ^ ((5 : ℝ) / 8)) := h1
      _ = ((1 + (C₀ + lipConst α u) + C₀) * T ^ ((3 : ℝ) / 4)) *
          (s ^ ((5 : ℝ) / 8) / s ^ ((3 : ℝ) / 4)) := e1
      _ = ((1 + (C₀ + lipConst α u) + C₀) * T ^ ((3 : ℝ) / 4)) *
          s ^ (-((1 : ℝ) / 8)) := by rw [e2]
      _ ≤ ((1 + (C₀ + lipConst α u) + C₀) * T ^ ((3 : ℝ) / 4)) *
          T ^ (-((1 : ℝ) / 8)) := hmul2
      _ = (1 + (C₀ + lipConst α u) + C₀) * T ^ ((5 : ℝ) / 8) := e3

/-- `1 ≤ D(T)` for `T ≥ 1` from the (iv) lemmas. -/
lemma horizonScale_ge_one {α : unitInterval} (hα : 0 < (α : ℝ)) {S : Type*}
    [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B) (u : ℝ)
    {T : ℝ} (hT : 1 ≤ T) : 1 ≤ horizonScale (affineMean P N B u) T := by
  obtain ⟨hm, hc, ht⟩ := affineMean_props hα h u
  exact (one_le_recordSize hm hc (by linarith)).trans
    (recordSize_le_horizon hm hc ht (by linarith))

/-- `le_horizon` wrapper for `m = affineMean`. -/
lemma le_horizonScale_of {α : unitInterval} (hα : 0 < (α : ℝ)) {S : Type*}
    [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B) (u : ℝ)
    {T s : ℝ} (hT : 0 < T) (hs : T ≤ s) :
    (T / s) ^ ((3 : ℝ) / 4) * recordSize (affineMean P N B u) s ≤
      horizonScale (affineMean P N B u) T :=
  le_horizon (affineMean_props hα h u).1 (affineMean_props hα h u).2.1
    (affineMean_props hα h u).2.2 hT hs

/-- `D(kT) ≤ k^{3/4} D(T)` for `k ≥ 1`, `T ≥ 1` from `horizon_le` and `le_horizon` (iv). -/
lemma horizonScale_mul_le {α : unitInterval} (hα : 0 < (α : ℝ)) {S : Type*}
    [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B) (u : ℝ)
    {T k : ℝ} (hT : (1 : ℝ) ≤ T) (hk : (1 : ℝ) ≤ k) :
    horizonScale (affineMean P N B u) (k * T) ≤
      k ^ ((3 : ℝ) / 4) * horizonScale (affineMean P N B u) T := by
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le one_pos hk
  apply horizon_le
  intro s hs
  have hs0 : (0 : ℝ) < s := (mul_pos hk0 hT0).trans_le hs
  have hTs : T ≤ s := le_trans (le_mul_of_one_le_left hT0.le hk) hs
  have e : (k * T / s) ^ ((3 : ℝ) / 4) =
      k ^ ((3 : ℝ) / 4) * (T / s) ^ ((3 : ℝ) / 4) := by
    rw [mul_div_assoc, Real.mul_rpow hk0.le (div_nonneg hT0.le hs0.le)]
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_horizonScale_of hα h u hT0 hTs)
    (Real.rpow_nonneg hk0.le _)

end AffineTails
end TetrominoDeposition.Speed
