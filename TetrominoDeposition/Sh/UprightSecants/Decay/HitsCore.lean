/-
Le Chen. T:sh-order, I4b, following SQ1 Q5d part (a). Deterministic core of Hits: from a
continuous flat deviation with the estimate Lower, the hits form a HitList, and a bounded run
length of halvings gives a power decay. Book, Chapter 20. Adapted: Ages/GapHits.lean
(gap_hits), Ages/GapPower.lean (gap_power) and Ages/GapHitPower.lean (hit_power). Adapted from
Sh/Decay/HitsCore.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.HitsRecords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical

variable {g : ℝ → ℝ} {L B h : Time → ℝ} {cap C c₁ ζ c : ℝ}

/-- The first level times of recordRatio along l R^i form a hit list, below M^(i+1). -/
lemma hit_times (hC : 0 < C) (hζ : 0 < ζ) (hc : 0 < c)
    (hE : Upright.Scale.Envelope g L B h cap) (hR : Upright.Scale.Ratios B h C c₁ ζ)
    (hcont : ContinuousOn L (Ici 1))
    (hlow : ∀ T : Time, 1 ≤ T →
      c * ((T : ℝ) / Real.log (2 + T)) ^ (1 / 4 : ℝ) ≤ 1 + L T) :
    ∃ (M : Time) (T : ℕ → Time), 1 < M ∧ HitList L B h T ∧ ∀ i, T i ≤ M ^ (i + 1) := by
  set A : ℝ := max 1 (C ^ (1 / ζ)) with hAdef
  set R : ℝ := max 2 (C * A) with hRdef
  have hR2 : 2 ≤ R := le_max_left _ _
  have hCA : C * A ≤ R := le_max_right _ _
  have hl1 : recordRatio L 1 = 1 + L 1 := by simp [recordRatio]
  have hl : 0 < recordRatio L 1 := by
    rw [hl1]
    refine lt_of_lt_of_le ?_ (hlow 1 le_rfl)
    have : (0:ℝ) < ((1 : Time) : ℝ) / Real.log (2 + ((1 : Time) : ℝ)) := by
      norm_num
      exact Real.log_pos (by norm_num)
    exact mul_pos hc (Real.rpow_pos_of_pos this _)
  obtain ⟨M, hM, hg⟩ := record_growth hc hlow hl (by linarith : (1:ℝ) ≤ R)
  have hφ : ContinuousOn (recordRatio L) (Ici 1) := by
    refine (continuousOn_const.add hcont).div
      (NNReal.continuous_coe.continuousOn.rpow_const fun _ _ => Or.inr (by norm_num)) ?_
    intro x hx
    exact (rpow_eighth_pos hx).ne'
  set l := recordRatio L 1
  have hpos (i : ℕ) : 0 < l * R ^ i := mul_pos hl (by positivity)
  have hsucc (i : ℕ) : l * R ^ (i + 1) = l * R ^ i * R := by ring
  choose T hT he hle using fun i : ℕ =>
    first_level (one_le_pow₀ hM.le : (1 : Time) ≤ M ^ (i + 1)) (hφ.mono Icc_subset_Ici_self)
      (le_mul_of_one_le_right hl.le (one_le_pow₀ (by linarith) : (1:ℝ) ≤ R ^ i)) (hg i)
  have hrec (i : ℕ) : B (T i) = 1 + L (T i) :=
    record_envelope hE (hT i).1 fun r hr => (hle i r hr).trans (he i).symm.le
  have hBv (i : ℕ) : B (T i) = l * R ^ i * (T i : ℝ) ^ (1 / 8 : ℝ) := by
    rw [hrec i]
    exact (div_eq_iff (rpow_eighth_pos (hT i).1).ne').mp (he i)
  have hmono (i : ℕ) : T i ≤ T (i + 1) := by
    by_contra! ht
    have hlt : l * R ^ i < l * R ^ (i + 1) := by
      rw [hsucc]
      exact lt_mul_of_one_lt_right (hpos i) (by linarith)
    exact hlt.not_ge ((he (i + 1)).symm.le.trans (hle i _ ⟨(hT (i + 1)).1, ht.le⟩))
  have hstep (i : ℕ) : R * B (T i) ≤ B (T (i + 1)) := by
    rw [hBv, hBv, hsucc, show R * (l * R ^ i * (T i : ℝ) ^ (1 / 8 : ℝ)) =
      l * R ^ i * R * (T i : ℝ) ^ (1 / 8 : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmono i) (by norm_num))
      (by positivity)
  have hratio (i : ℕ) : A ≤ (T (i + 1) : ℝ) / T i := by
    have hi := (hT i).1
    have hq := hR (T i) (T (i + 1)) hi (hmono i)
    dsimp only at hq
    have hs' := one_le_coe hi
    have hst' : (T i : ℝ) ≤ T (i + 1) := by exact_mod_cast hmono i
    have hBs := zero_lt_one.trans_le (hE (T i) hi).1
    have hr1 : (1:ℝ) ≤ T (i + 1) / T i := (one_le_div (by linarith)).mpr hst'
    have hpow : ((T (i + 1) : ℝ) / T i) ^ (1 - ζ) ≤ T (i + 1) / T i := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hr1 (show 1 - ζ ≤ 1 by linarith)
    have hRle : R ≤ B (T (i + 1)) / B (T i) := (le_div_iff₀ hBs).mpr (hstep i)
    have : C * A ≤ C * ((T (i + 1) : ℝ) / T i) :=
      hCA.trans (hRle.trans (hq.2.1.trans (mul_le_mul_of_nonneg_left hpow hC.le)))
    exact le_of_mul_le_mul_left this hC
  refine ⟨M, T, hM, ⟨fun i => (hT i).1, hrec, fun i => ?_, antitone_nat_of_succ_le fun i => ?_⟩,
    fun i => (hT i).2⟩
  · exact (mul_le_mul_of_nonneg_right hR2 (zero_le_one.trans (hE (T i) (hT i).1).1)).trans
      (hstep i)
  · exact ratio_anti hE hR hζ hC (hT i).1 (hmono i) (hratio i)

/-- **Deterministic core of part (a).** -/
theorem hits_core (hcap : cap ≤ 1) (hC : 0 < C) (hζ : 0 < ζ) (hc : 0 < c)
    (hE : Upright.Scale.Envelope g L B h cap) (hR : Upright.Scale.Ratios B h C c₁ ζ)
    (hcont : ContinuousOn L (Ici 1))
    (hlow : ∀ T : Time, 1 ≤ T →
      c * ((T : ℝ) / Real.log (2 + T)) ^ (1 / 4 : ℝ) ≤ 1 + L T)
    (hnot : ∀ T, HitList L B h T → ¬ LongLists h T) :
    ∃ σ C' : ℝ, 0 < σ ∧ 0 < C' ∧ ∀ t : Time, 1 ≤ t → h t ≤ C' * (t : ℝ) ^ (-σ) := by
  obtain ⟨M, T, hM, hl, hTM⟩ := hit_times hC hζ hc hE hR hcont hlow
  have hN : ∃ N : ℕ, 1 ≤ N ∧ ∀ i, h (T (i + N)) ≤ h (T i) / 2 := by
    have := hnot T hl
    unfold LongLists at this
    push Not at this
    exact this
  obtain ⟨N, hN1, hhalf⟩ := hN
  have hM' : (1:ℝ) < M := by exact_mod_cast hM
  have hY : (2:ℝ) < max 3 ((M : ℝ) ^ N) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨ξ, hξ, -, hp⟩ := gap_power_exponent hY
  have hK : (0:ℝ) < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hone {x : ℝ} (hx : 1 ≤ x) : (1 : Time) ≤ x.toNNReal := by
    simpa using Real.toNNReal_le_toNNReal hx
  have hdec := gap_power_hits hM' hN1 hK hY (le_max_right _ _) hξ hp
    (fun x => h x.toNNReal) (fun i => (T i : ℝ))
    (fun i => ⟨one_le_coe (hl.one i), by exact_mod_cast hTM i⟩)
    (fun x hx => ((hE _ (hone hx)).2.2.2.1.1.2).trans hcap)
    (fun s t hs hst => ratio_slope hE hR hζ (hone hs) (Real.toNNReal_le_toNNReal hst))
    (fun i => by simpa only [Real.toNNReal_coe] using hhalf i)
  refine ⟨ξ, 4 * max 1 (max 1 C), hξ, by positivity, fun t ht => ?_⟩
  have := hdec t (one_le_coe ht)
  rwa [Real.toNNReal_coe] at this

end TetrominoDeposition.Sh.UprightSecants.Decay
