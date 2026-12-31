/- Le Chen. P:sh-chord B4. Uniform centred moments at any output. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputsTarget
public import TetrominoDeposition.Cell.BlockFields

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}

private lemma pair_power {p : ℕ} (hp : p ≠ 0) (h80 : (p:ℝ≥0∞) ≤ 80)
    {Z : Ω → ℝ} {M : ℝ} (hz : MemLp Z 80 P) (hm : (eLpNorm Z 80 P).toReal ≤ M) :
    Integrable (fun ω => |Z ω|^p) P ∧ (∫ ω, |Z ω|^p ∂P) ≤ M^p := by
  have h := hz.mono_exponent h80
  refine ⟨by simpa only [Real.norm_eq_abs] using h.integrable_norm_pow hp,?_⟩
  have hle : (eLpNorm Z p P).toReal ≤ M := (ENNReal.toReal_mono hz.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le h80)).trans hm
  have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hle p
  rw [h.eLpNorm_eq_integral_rpow_norm (by simp [hp]) (by simp)] at hs
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs] at hs
  have hn : 0 ≤ ∫ ω, |Z ω|^p ∂P := integral_nonneg fun _ => by positivity
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _),Real.rpow_inv_natCast_pow hn hp] at hs

variable {r T v : ℝ}

lemma flat_power (hc : Inputs μ P N B) (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (i : ℤ) {p : ℕ} (hp : p ≠ 0) (h80 : (p:ℝ≥0∞) ≤ 80) :
    let M := scale μ P N B v T r
    let f := fun ω => chordScore μ N B r 0 i ω - r*v
    MemLp f p P ∧ (∫ ω, |f ω|^p ∂P) ≤ 2*M^p := by
  let f := fun y ω => chordScore μ N B r 0 y ω - r*v
  have he : IdentDistrib (f i) (f 0) P P :=
    (Cell.same_score hc .output 0 (chordTime μ r) i).comp (measurable_id.sub_const (r*v))
  obtain ⟨hx,hy,_,hm,_⟩ := (hs T (hr.trans hT)).2 r ⟨hr,hT⟩
  let A := X μ N B v r
  let C := Y μ N B v r
  have hA (ω : Ω) : max (f 0 ω) 0 ≤ A ω :=
    le_ciSup (f := fun y : Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ) => max (f y ω) 0)
      (finite_range _).bddAbove ⟨0,by simp⟩
  have hC (ω : Ω) : max (-f 0 ω) 0 = C ω := by simp only [C,Y,f,neg_sub]
  have h0 : MemLp (f 0) p P := by
    refine ((hx.add hy).mono_exponent h80).mono' he.aemeasurable_snd.aestronglyMeasurable ?_
    filter_upwards with ω
    change ‖f 0 ω‖ ≤ A ω + C ω
    rw [Real.norm_eq_abs,← hC]
    exact abs_le.mpr ⟨by linarith only [(le_max_right _ _).trans (hA ω),le_max_left (-f 0 ω) 0],
      by linarith only [(le_max_left _ _).trans (hA ω),le_max_right (-f 0 ω) 0]⟩
  have hpw : IdentDistrib (fun ω => |f i ω|^p) (fun ω => |f 0 ω|^p) P P :=
    he.comp (show Measurable (fun z : ℝ => |z|^p) from by fun_prop)
  refine ⟨he.symm.memLp_snd h0,hpw.integral_eq.trans_le ?_⟩
  obtain ⟨ia,ba⟩ := pair_power hp h80 hx ((le_max_left _ _).trans hm)
  obtain ⟨ic,bc⟩ := pair_power hp h80 hy ((le_max_right _ _).trans hm)
  have hi : Integrable (fun ω => |f 0 ω|^p) P := by
    simpa only [Real.norm_eq_abs] using h0.integrable_norm_pow hp
  refine (integral_mono_ae hi (ia.fun_add ic) ?_).trans ?_
  · filter_upwards with ω
    change |f 0 ω|^p ≤ |A ω|^p + |C ω|^p
    rcases le_total 0 (f 0 ω) with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
      rw [abs_of_nonneg h]
      exact ((le_max_left _ _).trans (hA ω)).trans (le_abs_self _)
    · apply le_add_of_nonneg_of_le (by positivity)
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
      rw [abs_of_nonpos h,← hC]
      exact (le_max_left _ _).trans (le_abs_self _)
  · rw [integral_add ia ic,two_mul]
    exact add_le_add ba bc

lemma flat_fourth (hc : Inputs μ P N B) (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (i : ℤ) :
    let M := scale μ P N B v T r
    let f := fun ω => chordScore μ N B r 0 i ω - r*v
    MemLp f 4 P ∧ (∫ ω, (f ω)^4 ∂P) ≤ 2*M^4 := by
  simpa only [Nat.cast_ofNat,(show Even 4 from by decide).pow_abs] using
    flat_power hc hs hr hT i (p := 4) (by decide) (by norm_num)

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
