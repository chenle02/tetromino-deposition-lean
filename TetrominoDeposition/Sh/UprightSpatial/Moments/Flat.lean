/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Flat.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Growth
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.UprightSpatial.Moments

open Graphical Upright
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell.FlatIncrements

lemma early (ha : AnchorMoments.{u}) (p : ℕ) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t ≤ 2 → ∀ n : ℕ,
        lpNorm (Ties.diff N t n) p P ≤ K := by
  obtain ⟨C,hC,H⟩ := ha.1 p 2
  refine ⟨C+C,by positivity,?_⟩
  intro Ω _ P _ N hn t ht n
  have hsp : (Sh.span (initialWindow t) : ℝ) ≤ 2 := by
    simp only [span,initialWindow,tsub_zero]
    exact_mod_cast ht
  have M (i : ℤ) : MemLp (field N t 0 i) p P ∧
      lpNorm (field N t 0 i) p P ≤ C := by
    have e := (H (3/4) (by constructor <;> norm_num) Ω P N hn _ hsp).1 i .output 0
    simp only [ENNReal.coe_natCast,abs_zero,add_zero,mul_one] at e
    refine ⟨e.1,?_⟩
    simpa only [toReal_eLpNorm,ENNReal.toReal_ofReal hC.le] using!
      ENNReal.toReal_mono ENNReal.ofReal_ne_top e.2
  exact (lpNorm_sub_le (g:=field N t 0 n) (M 0).1 (by exact_mod_cast hp)).trans
    (add_le_add (M 0).2 (M n).2)

omit [IsProbabilityMeasure P] in
lemma root_bound {X : Ω → ℝ} {n p : ℕ} {D : ℝ} (hp : 1 ≤ p)
    (hm : MemLp X (↑(2*p:ℕ)) P)
    (hx : ∫ ω, |X ω|^(2*p) ∂P ≤ D * (n:ℝ)^p) :
    lpNorm X (↑(2*p:ℕ)) P ≤ (1+|D|) * √(n:ℝ) := by
  have h0 : 2*p ≠ 0 := by omega
  have he : lpNorm X (↑(2*p:ℕ)) P ^ (2*p) = ∫ ω, |X ω|^(2*p) ∂P := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness)
      hm.aestronglyMeasurable,ENNReal.toReal_natCast,Real.rpow_inv_natCast_pow
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) h0]
    simp only [Real.rpow_natCast,Real.norm_eq_abs]
  apply le_of_pow_le_pow_left₀ h0 (by positivity)
  rw [he,mul_pow,pow_mul (√(n:ℝ)),Real.sq_sqrt (Nat.cast_nonneg n)]
  exact hx.trans (mul_le_mul_of_nonneg_right ((le_abs_self D).trans
    ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg _)) h0))) (by positivity))

theorem flat_of_gains (hm : ScoreMaxima) (ha : AnchorMoments.{u})
    (hs : Tilts.NearZero.{u}) (hi : Ties.Identity.{u}) {C : ℕ → ℝ}
    (hw : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ,
      let g := fun a : ℤ => (1 + |(a:ℝ)/4|)^p * Ties.gain P N t n a
      Summable g ∧ ∑' a, g a ≤ C p *
        (∫ ω, (1 + |Ties.diff N t n ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2))) :
    ∃ F : ℝ → ℝ, (∀ q, 1 ≤ q → 0 < F q) ∧ FlatBound.{u} F := by
  obtain ⟨K,hK⟩ := one_moments hm ha hs
  choose E hE He using fun j : ℕ => early ha (2*(j+1)) (by omega)
  let D := fun p : ℕ => growthConstant p (C (2*p-2)) (K (2*p))
  let F := fun q : ℝ => max (E ⌈q⌉₊) (1 + |D (⌈q⌉₊ + 1)|)
  refine ⟨F,fun q _ => lt_of_lt_of_le (hE _) (le_max_left _ _),?_⟩
  intro q hq n hn Ω _ P _ N hN t _ X
  let p := ⌈q⌉₊ + 1
  have hp : 1 ≤ p := by unfold p; omega
  have hle : ENNReal.ofReal q ≤ ↑(2*p:ℕ) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((Nat.le_ceil q).trans (Nat.cast_le.mpr (by unfold p; omega)))
  have hd := fixed_diff ha hN t n (2*p)
  have he : X = -(Ties.diff N t n) := by
    funext ω
    simp [X,Ties.diff]
  rw [he,lpNorm_neg]
  refine ⟨(hd.mono_exponent hle).neg,
    le_trans (ENNReal.toReal_mono hd.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hle)) ?_⟩
  rw [toReal_eLpNorm]
  rcases le_total t 2 with ht|ht
  · have h1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    exact (He ⌈q⌉₊ Ω P N hN t ht n).trans
      ((le_mul_of_one_le_right (hE _).le h1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
  have M := even_moment ha hi hN ht (hw Ω P N hN t ht) (hK Ω P N hN t) hp n hn
  exact (root_bound hp hd M).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.sqrt_nonneg _))

end TetrominoDeposition.Sh.UprightSpatial.Moments
