/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/BandPenalty.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Suffix
public import TetrominoDeposition.Cell.PhysicalScaleRatioLength

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical
open Cell.PhysicalScaleRatio (band_exists_cover band_L_le_abs_y measureReal_bad_of_bands
  exp_linear_threshold_eq exists_intervalPenalty_band_union_small)

universe u

variable {C c eps : ℝ}

private lemma band_allowance {M B : ℝ} {m y : ℤ} (he : 0 < eps) (hb : 0 < B)
    (hy : |(y:ℝ) - (m:ℝ)*B^2| ≤ B^2) :
    (M + eps*((m.natAbs:ℝ)-1))*B ≤ M*B + eps*|(y:ℝ)|/B := by
  have hl := band_L_le_abs_y (by positivity : 0 < B^2) hy
  rw [add_mul, add_le_add_iff_left, le_div_iff₀ hb]
  exact le_trans (le_of_eq (by ring : eps * ((m.natAbs:ℝ) - 1) * B * B =
    eps * (((m.natAbs:ℝ) - 1) * B^2))) (mul_le_mul_of_nonneg_left hl he.le)

/-- One constant works for every output age up to the horizon and every
realization of the clock law. Only the cut r = 0 is needed in each band. -/
lemma band_penalty (hC : 0 < C) (hc : 0 < c) (he : 0 < eps) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} {v t₀ : ℝ} {b : ℝ → ℝ} {T s : Time},
        Clocks P N → TailBounds P N v b C c t₀ → t₀ ≤ (T:ℝ) → s ≤ T → 0 < b T →
        P.real {ω | ∃ (x y : ℤ) (q : ℝ), best (3/4) (N ω) full 0 s x y = ↑q ∧
          M * b T + eps * |(y:ℝ)| / b T - |(x:ℝ)-y| / (2 * b T) < q - (s:ℝ)*v} ≤
          1/10 := by
  obtain ⟨M,hM,hsmall⟩ := exists_intervalPenalty_band_union_small (τ := 1/10)
    hC hc he (by norm_num) 1
  refine ⟨M,(le_max_left _ _).trans hM,?_⟩
  intro Ω _ P _ N v t₀ b T s hcl ht hT hs hb
  let J := fun m : ℤ => {y : ℤ | |(y:ℝ) - (m:ℝ)*(b T)^2| ≤ (b T)^2}
  let z := fun m : ℤ => M + eps * ((m.natAbs:ℝ) - 1)
  let E := fun m : ℤ => {ω | shortExcess (N ω) s (J m) v (b T) (z m)}
  have hdiam (m : ℤ) : ∀ i ∈ J m, ∀ j ∈ J m, |(i:ℝ)-j| ≤ 2 * (b T)^2 := by
    intro i hi j hj
    change |(i:ℝ) - (m:ℝ)*(b T)^2| ≤ (b T)^2 at hi
    change |(j:ℝ) - (m:ℝ)*(b T)^2| ≤ (b T)^2 at hj
    have htri := abs_sub_le (i:ℝ) ((m:ℝ)*(b T)^2) (j:ℝ)
    rw [abs_sub_comm ((m:ℝ)*(b T)^2) (j:ℝ)] at htri
    linarith only [hi,hj,htri]
  have hbound (m : ℤ) : P.real (E m) ≤
      C * (Real.exp (c*eps) * Real.exp (-(c*M))) * Real.exp (-(c*eps)) ^ m.natAbs := by
    have hz : 1 ≤ z m := by
      dsimp only [z]
      linarith only [(le_max_right _ _).trans hM,
        mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) m.natAbs)]
    refine (shortExcess_bound hcl ht hT hs hz (hdiam m)).trans_eq ?_
    dsimp only [z]
    rw [exp_linear_threshold_eq, mul_assoc C]
  have hq : Real.exp (-(c*eps)) < 1 := Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (mul_pos hc he))
  refine le_trans (measureReal_bad_of_bands (by positivity) (by positivity) hq ?_ hbound)
    (le_trans (le_of_eq ?_) hsmall)
  · rintro ω ⟨x,y,q,hxy,hfail⟩
    obtain ⟨m,hm⟩ := band_exists_cover (by positivity : 0 < (b T)^2) y
    refine mem_iUnion.mpr ⟨m,y,hm,x,q,hxy,?_⟩
    exact (band_allowance he hb hm).trans_lt (sub_lt_iff_lt_add.mp hfail)
  · ring

end TetrominoDeposition.Sh.Upright.Inverse.Search
