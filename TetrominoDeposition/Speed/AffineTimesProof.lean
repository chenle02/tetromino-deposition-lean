/-
Le Chen. Proof of `AffineTimes`. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.AffineTimesBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Filter Set Topology

namespace TetrominoDeposition.Speed

variable {m : ℝ → ℝ}

/-- φ(s) = (1 + m(s))/s^{3/4} tends to 0. -/
lemma ratio_tendsto (ht : Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0)) :
    Tendsto (fun s => (1 + m s) / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)
  have h := h1.add ht
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [add_div, Real.rpow_neg hs.le, one_div]

/-- A time t ≥ T₀, t ≥ 1, with D(t) = 1 + m(t): a record time τ of m beyond
T₀, then a point t ≥ τ where (1 + m)/s^{3/4} is largest on [τ, ∞). -/
lemma exists_horizon_eq (hm : ∀ s, 0 ≤ s → 0 ≤ m s) (hc : ContinuousOn m (Ici 0))
    (hu : ¬ BddAbove (m '' Ici 0))
    (ht : Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0)) (T₀ : ℝ) :
    ∃ t, T₀ ≤ t ∧ 1 ≤ t ∧ horizonScale m t = 1 + m t := by
  set T₁ := max T₀ 1
  -- a record time τ > T₁
  obtain ⟨_, ⟨j, hj, rfl⟩, hjL⟩ := not_bddAbove_iff.1 hu (sSup (m '' Icc 0 T₁))
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 j).Nonempty from ⟨0, left_mem_Icc.2 hj⟩) (hc.mono Icc_subset_Ici_self)
  have hrec : ∀ i ∈ Icc 0 τ, m i ≤ m τ := fun i hi =>
    isMaxOn_iff.1 hmax i ⟨hi.1, hi.2.trans hτ.2⟩
  have hτj : m j ≤ m τ := isMaxOn_iff.1 hmax j ⟨hj, le_rfl⟩
  have hτT : T₁ < τ := by
    by_contra h
    have := le_csSup (record_bdd hc T₁) (mem_image_of_mem m ⟨hτ.1, not_lt.1 h⟩)
    linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos ((le_max_right T₀ 1).trans hτT.le)
  -- φ and its maximum on [τ, ∞)
  set φ := fun s => (1 + m s) / s ^ ((3 : ℝ) / 4)
  have hφτ : 0 < φ τ := div_pos (by linarith [hm τ hτ0.le]) (Real.rpow_pos_of_pos hτ0 _)
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((ratio_tendsto ht).eventually_lt_const hφτ)
  set S' := max S τ
  have hcont : ContinuousOn φ (Icc τ S') := by
    refine ContinuousOn.div (continuousOn_const.add (hc.mono fun x hx => ?_))
      (continuousOn_id.rpow_const fun x _ => Or.inr (by norm_num)) fun x hx => ?_
    · exact hτ0.le.trans hx.1
    · exact (Real.rpow_pos_of_pos (hτ0.trans_le hx.1) _).ne'
  obtain ⟨t, htI, htmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc τ S').Nonempty from ⟨τ, left_mem_Icc.2 (le_max_right S τ)⟩) hcont
  have hglob : ∀ x, τ ≤ x → φ x ≤ φ t := by
    intro x hx
    by_cases hxS : x ≤ S'
    · exact isMaxOn_iff.1 htmax x ⟨hx, hxS⟩
    · have h1 := hS x ((le_max_left S τ).trans (not_le.1 hxS).le)
      have h2 := isMaxOn_iff.1 htmax τ ⟨le_rfl, le_max_right S τ⟩
      exact (h1.trans_le h2).le
  have ht0 : 0 < t := hτ0.trans_le htI.1
  have htp : 0 < t ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos ht0 _
  have hφt0 : 0 ≤ φ t := hφτ.le.trans (hglob τ le_rfl)
  have hφt : φ t * t ^ ((3 : ℝ) / 4) = 1 + m t := div_mul_cancel₀ _ htp.ne'
  -- for x ≥ τ: 1 + m x ≤ φ(t) x^{3/4}
  have hx : ∀ x, τ ≤ x → 1 + m x ≤ φ t * x ^ ((3 : ℝ) / 4) := by
    intro x hx
    have hxp : 0 < x ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (hτ0.trans_le hx) _
    have := hglob x hx
    rwa [div_le_iff₀ hxp] at this
  refine ⟨t, (le_max_left T₀ 1).trans (hτT.le.trans htI.1),
    (le_max_right T₀ 1).trans (hτT.le.trans htI.1), le_antisymm ?_ ?_⟩
  · refine horizon_le fun s hs => ?_
    have hs0 : 0 < s := ht0.trans_le hs
    have hτs : τ ≤ s := htI.1.trans hs
    have hsβ : ∀ x, 0 ≤ x → x ≤ s → x ^ ((3 : ℝ) / 4) ≤ s ^ ((3 : ℝ) / 4) :=
      fun x h0 h1 => Real.rpow_le_rpow h0 h1 (by norm_num)
    have ha : recordSize m s ≤ φ t * s ^ ((3 : ℝ) / 4) := by
      refine recordSize_le hs0.le fun j hj => ?_
      by_cases hjτ : j ≤ τ
      · calc 1 + m j ≤ 1 + m τ := by linarith [hrec j ⟨hj.1, hjτ⟩]
          _ ≤ φ t * τ ^ ((3 : ℝ) / 4) := hx τ le_rfl
          _ ≤ φ t * s ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left (hsβ τ hτ0.le hτs) hφt0
      · have hτj' : τ ≤ j := (not_le.1 hjτ).le
        calc 1 + m j ≤ φ t * j ^ ((3 : ℝ) / 4) := hx j hτj'
          _ ≤ φ t * s ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left (hsβ j hj.1 hj.2) hφt0
    calc (t / s) ^ ((3 : ℝ) / 4) * recordSize m s
        ≤ (t / s) ^ ((3 : ℝ) / 4) * (φ t * s ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg (div_nonneg ht0.le hs0.le) _)
      _ = φ t * ((t / s) ^ ((3 : ℝ) / 4) * s ^ ((3 : ℝ) / 4)) := by ring
      _ = 1 + m t := by rw [div_rpow_mul_rpow ht0.le hs0, hφt]
  · exact (le_recordSize hc (show t ∈ Icc 0 t from ⟨ht0.le, le_rfl⟩)).trans
      (recordSize_le_horizon hm hc ht ht0)

/-- Unit (iv) clause A. -/
theorem affineTimes : AffineTimes := by
  intro m hm hc hu ht
  refine ⟨fun T hT => ?_, fun T hT T' hT' hle => ?_, fun T hT k hk => ?_, ?_,
    exists_horizon_eq hm hc hu ht⟩
  · -- 1 ≤ D(T)
    exact (one_le_recordSize hm hc (by linarith)).trans
      (recordSize_le_horizon hm hc ht (by linarith))
  · -- D nondecreasing: the term at s is the term at s T'/T for D(T')
    have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
    have hT'0 : 0 < T' := hT0.trans_le hle
    refine horizon_le fun s hs => ?_
    have hs0 : 0 < s := hT0.trans_le hs
    have hs' : T' ≤ s * T' / T := by
      rw [le_div_iff₀ hT0]; nlinarith
    have hss : s ≤ s * T' / T := by
      rw [le_div_iff₀ hT0]; nlinarith
    have e : T' / (s * T' / T) = T / s := by
      field_simp
    calc (T / s) ^ ((3 : ℝ) / 4) * recordSize m s
        ≤ (T / s) ^ ((3 : ℝ) / 4) * recordSize m (s * T' / T) :=
          mul_le_mul_of_nonneg_left (recordSize_mono hc hs0.le hss)
            (Real.rpow_nonneg (div_nonneg hT0.le hs0.le) _)
      _ = (T' / (s * T' / T)) ^ ((3 : ℝ) / 4) * recordSize m (s * T' / T) := by rw [e]
      _ ≤ horizonScale m T' := le_horizon hm hc ht hT'0 hs'
  · -- D(kT) ≤ k^{3/4} D(T)
    have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
    refine horizon_le fun s hs => ?_
    have hs0 : 0 < s := (mul_pos (lt_of_lt_of_le one_pos hk) hT0).trans_le hs
    have hTs : T ≤ s := le_trans (le_mul_of_one_le_left hT0.le hk) hs
    rw [mul_div_assoc, Real.mul_rpow (by linarith) (div_nonneg hT0.le hs0.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_horizon hm hc ht hT0 hTs)
      (Real.rpow_nonneg (by linarith) _)
  · -- D → ∞
    refine tendsto_atTop_atTop.2 fun b => ?_
    obtain ⟨_, ⟨j, hj, rfl⟩, hb⟩ := not_bddAbove_iff.1 hu b
    refine ⟨max j 1, fun T hT => ?_⟩
    have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right j 1).trans hT)
    have h1 := le_recordSize hc (show j ∈ Icc 0 T from ⟨hj, (le_max_left j 1).trans hT⟩)
    have h2 := recordSize_le_horizon hm hc ht hT0
    linarith [hm j hj]

end TetrominoDeposition.Speed
