/-
Le Chen. D. Uniform first-moment lower bound, including n = 1. The fourth-power
conversion follows Ring/ScalarCount/Interpolation.lean (fourth).
-/
module

public import TetrominoDeposition.Sh.Spatial.Lower
public import TetrominoDeposition.Cell.FixedSpaceAnalysis

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Ages

variable {C : ℝ → ℝ} {ν : Measure (Profile ℝ)}

lemma one_from_two (ha : AnchorAttains.{u} 0 ν) :
    (∫ z, |z 2| ∂ν) ≤ 2 * ∫ z, |z 1| ∂ν := by
  have i := ha.2.2.2.1
  have L := ha.2.2.1 1
  have he : (∫ z, |z 2 - z 1| ∂ν) = ∫ z, |z 1| ∂ν := by
    have hy := L.integral_comp (i 1).abs.aestronglyMeasurable
    simpa only [Function.comp_def,repin,shift,zero_add,one_add_one_eq_two] using hy
  have m : Integrable (fun z => |z 2 - z 1|) ν := ((i 2).sub (i 1)).abs
  have h := integral_mono (i 2).abs (m.add (i 1).abs) (fun z => by
    change |z 2| ≤ |z 2 - z 1| + |z 1|
    simpa using abs_add_le (z 2 - z 1) (z 1))
  rw [integral_add' m (i 1).abs,he,← two_mul] at h
  exact h

lemma first_at_scale (ha : AnchorAttains.{u} 0 ν)
    {n : ℕ} (hn : 1 ≤ n) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (h2 : MemLp (fun z : Profile ℝ => z n) 2 ν)
    (h4 : MemLp (fun z : Profile ℝ => z n) 4 ν)
    (h₂ : c * n ≤ ∫ z, z n ^ 2 ∂ν)
    (h₄ : lpNorm (fun z : Profile ℝ => z n) 4 ν ≤ K * √(n:ℝ)) :
    c / (2 * √(2 * K^4 / c)) * √(n:ℝ) ≤ ∫ z, |z n| ∂ν := by
  let _ := ha.1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : Integrable (fun z : Profile ℝ => |z n|^4) ν := by
    have ht : MemLp (fun z : Profile ℝ => z n) (↑(4:ℕ)) ν := by simpa using h4
    simpa only [Real.norm_eq_abs] using ht.integrable_norm_pow (by decide)
  refine Cell.FixedSpaceProof.first_lower (Y:=fun z : Profile ℝ => z n)
    (Real.sqrt_pos.mpr hn0) hc (pow_pos hK 4)
    (ha.2.2.2.1 n).abs h2.integrable_sq hi ?_ ?_
  · rwa [Real.sq_sqrt hn0.le]
  · rw [← mul_pow]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ lpNorm_nonneg h₄ 4)
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h4.aestronglyMeasurable]
    have hp : 0 ≤ ∫ z, |z n|^4 ∂ν := integral_nonneg fun _ => by positivity
    norm_num [Real.norm_eq_abs,Real.rpow_ofNat]
    simpa using (Real.rpow_inv_natCast_pow (n:=4) hp (by decide)).symm

theorem profile_of_flat (hm : ScoreMaxima) (hs : SquareConversion)
    (hl : AnchorLaws.{u}) (hg : AnchorSpeedShape.{u}) (hu : TiltedColumnMean.{u})
    (hf : AnchorFlatMoments.{u} C) (hv : AnchorVarianceLower.{u}) :
    ∃ c : ℝ, 0 < c ∧ AnchorProfileMoments.{u} c C := by
  obtain ⟨c,hc,hinc⟩ := eventual_increments hs hl hg hu hf hv
  let K := 1 + |C 4|
  let b := c / (2 * √(2 * K^4 / c))
  have hK : 0 < K := by unfold K; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b/2, by positivity, ?_⟩
  intro ν ha hp q hq n hn Y m L
  obtain ⟨hy,hle,hup⟩ := profile_norm hm ha hp hf hq hn
  refine ⟨hy, ?_, hle, hup⟩
  obtain ⟨Ω,_,P,_,N,_,hN⟩ := Cell.bits_exist.{u} 1
  have lower (j : ℕ) (hj : 2 ≤ j) : b * √(j:ℝ) ≤ ∫ z, |z j| ∂ν := by
    have hj' : 1 ≤ j := by omega
    have h₂ := profile_second hm ha hp hf hN.1 hj' (hinc Ω P N hN.1 j hj)
    have h2 := (profile_norm hm ha hp hf one_le_two hj').1
    have h4 := profile_norm hm ha hp hf (q:=4) (by norm_num) hj'
    rw [ENNReal.ofReal_ofNat] at h2 h4
    exact first_at_scale ha hj' hc hK h2 h4.1 h₂
      (h4.2.2.trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (Real.sqrt_nonneg _)))
  by_cases he : n = 1
  · subst n
    have h := (lower 2 le_rfl).trans (one_from_two ha)
    have hh : (1:ℝ) ≤ √(2:ℝ) := Real.one_le_sqrt.mpr (by norm_num)
    dsimp only [m,Y]
    norm_num at h ⊢
    linarith only [h,le_mul_of_one_le_right hb.le hh]
  exact (mul_le_mul_of_nonneg_right (half_le_self hb.le) (Real.sqrt_nonneg _)).trans
    (lower n (by omega))

end TetrominoDeposition.Sh.AnchorMoment
