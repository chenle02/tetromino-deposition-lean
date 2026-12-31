/-
Le Chen. First moments under a `SlopeLimit`: E_ν |grad P j| ≤ gradBound α u + |u| (truncated
tests against the averages, then monotone convergence), and every coordinate of a pinned limit
profile is integrable (telescoping). Book, Chapter 14 (I3).
-/
module

public import TetrominoDeposition.Speed.SlopeTest
public import TetrominoDeposition.Speed.AverageMarkov

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

lemma grad_continuous (j : ℤ) : Continuous (fun P : Profile ℝ => grad P j) :=
  (continuous_apply _).sub (continuous_apply _)

/-- Coordinates of a pinned profile are sums of gradients. -/
lemma profile_sum {P : Profile ℝ} (h0 : P 0 = 0) (n : ℕ) :
    P n = ∑ k ∈ Finset.range n, grad P k ∧
      P (-(n:ℤ)) = -∑ k ∈ Finset.range n, grad P (-(k:ℤ) - 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ, ← ih.1, Nat.cast_succ]
      unfold grad; ring
    · rw [Finset.sum_range_succ, neg_add, ← ih.2]
      have e1 : (-((n+1 : ℕ) : ℤ)) = -(n:ℤ) - 1 := by push_cast; ring
      have e2 : -(n:ℤ) - 1 + 1 = -(n:ℤ) := by ring
      rw [e1]
      unfold grad
      rw [e2]
      ring

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma slope_grad_trunc (hl : SlopeLimit X u ν) (j : ℤ) {K : ℝ} (hK : 0 ≤ K) :
    ∫ P, min |grad P j| K ∂ν ≤ gradBound X.α u + |u| := by
  haveI := X.prob
  refine slope_bounded hl ((grad_continuous j).abs.min continuous_const)
    ⟨K, fun P => ?_⟩ ⟨{j, j+1}, fun P Q h => ?_⟩ fun t ht => ?_
  · rw [abs_of_nonneg (le_min (abs_nonneg _) hK)]; exact min_le_right _ _
  · simp only [grad]
    rw [h (by simp), h (by simp)]
  · have hg := gradient_integrable X 0 t u j
    calc ∫ ω, min |grad (repin fun i => X.score 0 t u i ω) j| K ∂X.law
        ≤ ∫ ω, (|X.gradient 0 t u j ω| + |u|) ∂X.law := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun ω => le_min (abs_nonneg _) hK)
            (hg.abs.add (integrable_const _)) (Eventually.of_forall fun ω => ?_)
          show min |grad (slopeProfile X u t ω) j| K ≤ _
          rw [grad_slopeProfile]
          have h := abs_add_le (X.gradient 0 t u j ω) (-u)
          rw [abs_neg, ← sub_eq_add_neg] at h
          exact (min_le_left _ _).trans h
      _ ≤ gradBound X.α u + |u| := by
          rw [integral_add hg.abs (integrable_const _)]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          linarith [site_abs_le X u j ht]

/-- The gradients of a slope limit are integrable, with the uniform bound. -/
theorem slope_grad (hl : SlopeLimit X u ν) (j : ℤ) :
    Integrable (fun P => grad P j) ν ∧ ∫ P, |grad P j| ∂ν ≤ gradBound X.α u + |u| := by
  haveI := hl.1
  set B := gradBound X.α u + |u|
  have hB : 0 ≤ B := add_nonneg (gradBound_nonneg X.pos u) (abs_nonneg u)
  have hm : Measurable (fun P : Profile ℝ => |grad P j|) := (grad_continuous j).abs.measurable
  have hsup (P : Profile ℝ) :
      ENNReal.ofReal |grad P j| = ⨆ n : ℕ, ENNReal.ofReal (min |grad P j| n) := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge |grad P j|
    exact le_iSup_of_le n (by rw [min_eq_left hn])
  have hfin : ∫⁻ P, ENNReal.ofReal |grad P j| ∂ν ≤ ENNReal.ofReal B := by
    rw [lintegral_congr hsup,
      lintegral_iSup (fun n => (hm.min measurable_const).ennreal_ofReal)
        (fun m n hmn P => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn)))]
    refine iSup_le fun n => ?_
    have hi : Integrable (fun P => min |grad P j| (n:ℝ)) ν :=
      Integrable.of_bound (hm.min measurable_const).aestronglyMeasurable n
        (Eventually.of_forall fun P => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
          exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun P => le_min (abs_nonneg _) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (slope_grad_trunc hl j (Nat.cast_nonneg n))
  have habs : Integrable (fun P => |grad P j|) ν :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun P => abs_nonneg _)).2 (hfin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨?_, ?_⟩
  · have := (integrable_norm_iff (grad_continuous j).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs] using habs)
    exact this
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun P => abs_nonneg _)
      hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB hfin

/-- Every coordinate of a slope limit is integrable. -/
theorem slope_coord_integrable (hl : SlopeLimit X u ν) (i : ℤ) :
    Integrable (fun P => P i) ν := by
  have hs (k : ℤ) := (slope_grad hl k).1
  rcases Int.natAbs_eq i with h | h
  · refine (integrable_finsetSum (Finset.range i.natAbs) fun k _ => hs k).congr ?_
    filter_upwards [hl.2.1] with P hP
    have e : P i = P (i.natAbs : ℤ) := by rw [← h]
    rw [e, (profile_sum hP i.natAbs).1]
  · refine (integrable_finsetSum (Finset.range i.natAbs)
      fun k _ => hs (-(k:ℤ) - 1)).neg.congr ?_
    filter_upwards [hl.2.1] with P hP
    have e : P i = P (-(i.natAbs : ℤ)) := by rw [← h]
    rw [e, (profile_sum hP i.natAbs).2]
    rfl

end TetrominoDeposition.Speed
