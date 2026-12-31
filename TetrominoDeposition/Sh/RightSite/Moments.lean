/-
Le Chen. P:sh-cuts, Chapter 20. Translate V1 increments, apply the dyadic oscillation
estimate, then bound the gap after subtracting the two maximal offers.
-/
module

public import TetrominoDeposition.Sh.RightSite.Field
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Cell.SpatialOscillationClosure
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Cuts
open Graphical Anchor Vacancy Gaussian

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

private lemma transfer_moment {X Y : Ω → ℝ} {p c s : ℝ} (hp : 0 < p) (hs : 0 ≤ s)
    (hm : MemLp X (ENNReal.ofReal p) P)
    (hb : lpNorm X (ENNReal.ofReal p) P ≤ c * s) (he : X =ᵐ[P] Y) :
    Endgame.Moment P Y p (|c| ^ p) s := by
  have hn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hi := hm.integrable_norm_rpow hn ENNReal.ofReal_ne_top
  have hu : (fun ω => ‖X ω‖ ^ p) =ᵐ[P] fun ω => |Y ω| ^ p := by
    filter_upwards [he] with ω h
    rw [h,Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal hp.le] at hi
  refine ⟨hm.aestronglyMeasurable.aemeasurable.congr he,hi.congr hu,?_⟩
  have h := Real.rpow_le_rpow lpNorm_nonneg
    (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self c) hs)) hp.le
  rw [lpNorm_eq_integral_norm_rpow_toReal hn ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,Real.rpow_inv_rpow (integral_nonneg fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _) hp.ne',Real.mul_rpow (abs_nonneg _) hs] at h
  rw [← integral_congr_ae hu]
  exact h

variable [IsProbabilityMeasure P]

lemma field_moments {C : ℝ → ℝ} (hm : AnchorFlatMoments.{u} C)
    (hc : Clocks P N) {T : Time} (ht : 0 < T) :
    Cell.SpatialMoments P (fun ω => field T (N ω)) (fun p => |C p| ^ (p : ℝ)) := by
  intro p hp y m hmem
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hc' := shifted_clocks hc y
  obtain ⟨hx,hb⟩ := hm p hp' m hmem Ω P _ hc' T ht
  refine transfer_moment (zero_lt_one.trans_le hp') (Real.sqrt_nonneg _) hx hb ?_
  filter_upwards [(depth_and_good hc).2,(depth_and_good hc').2] with ω hn hn'
  simp only [anchorScore,← field_score hn',field_shift hn,zero_add,add_comm (m : ℤ) y]

lemma field_oscillation (hm : ∃ C, AnchorFlatMoments.{u} C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
        (M : S → Counts), Clocks Q M → ∀ T : Time, 0 < T → ∀ d : ℕ, 1 ≤ d →
        let O := fun ω => oscillation d 0 (field T (M ω))
        Integrable (fun ω => O ω ^ 2) Q ∧ (∫ ω, O ω ^ 2 ∂Q) ≤ K * d := by
  obtain ⟨C,hC⟩ := hm
  obtain ⟨K,hK,hu⟩ := Cell.spatialOscillation.{u}.1
    (fun p => |C p| ^ (p : ℝ)) 2 (by norm_num)
  refine ⟨K,hK,?_⟩
  intro S _ Q _ M hc T ht d hd
  obtain ⟨_,hi,hb⟩ := hu S Q _ (field_moments hC hc ht) d hd 0
  simp only [Real.rpow_two,sq_abs,Real.sq_sqrt (Nat.cast_nonneg d)] at hi hb
  exact ⟨hi,hb⟩

/-- Choose the maximizing offer before the clocks. The maximizing path
may use a different source. Both lie in the same spatial interval. -/
lemma gap_bound {n : Counts} (hn : good n) (T : Time) (A : Sources) (r : ℝ)
    {d : ℕ} (ha : ∀ i, A.site i ∈ Icc (-(d : ℤ)) 0)
    (k : Fin A.size) (hk : ∀ i, A.offer i ≤ A.offer k) :
    (delta n T A (single d r) - (A.offer k - r)) ^ 2 ≤
      4 * oscillation d 0 (field T n) ^ 2 := by
  let O := oscillation d 0 (field T n)
  have h (i : Fin A.size) : |field T n (A.site i) - field T n 0| ≤ O := by
    obtain ⟨hl,hr⟩ := ha i
    exact Cell.SpatialOscillation.inside (field T n) (by omega) (by omega)
  have hj : |field T n d - field T n 0| ≤ O :=
    Cell.SpatialOscillation.inside (field T n) (by omega) (by omega)
  obtain ⟨i,hi⟩ := offered_at T A n
  have he : |delta n T A (single d r) - (A.offer k - r)| ≤ 2 * O := by
    rw [gap_eq hn,abs_le]
    constructor
    · linarith only [offered_le (T := T) (n := n) k,(abs_le.mp (h k)).1,(abs_le.mp hj).2]
    · linarith only [hi,hk i,(abs_le.mp (h i)).2,(abs_le.mp hj).1]
  have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,show (2 : ℝ) ^ 2 = 4 by norm_num] at hu
  exact hu

end TetrominoDeposition.Sh.Cuts
