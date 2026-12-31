/- Le Chen. Each rescaled increment converges to the drifted Brownian increment,
including when the limiting interval is a singleton. The characteristic function
argument follows Mathlib.Probability.CentralLimitTheorem with triangular rows. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Sample
public import TetrominoDeposition.Goe.GeoWalk.Exponent
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology

namespace TetrominoDeposition.Goe.Geo.Tilt

def scaledH (n : ℕ) (ω : Sample) (j : ℤ) : ℝ := (H n ω j - j) / height n

lemma scaledH_meas (n : ℕ) : Measurable (scaledH n) := by
  have := H_meas n
  unfold scaledH
  fun_prop

lemma increment (n : ℕ) (i j : ℤ) (h : i ≤ j) (ω : Sample) :
    scaledH n ω j - scaledH n ω i =
      (height n)⁻¹ * ∑ k ∈ Finset.Ico i j, (ω (n,k) - 1) := by
  have c : ((Finset.Ico i j).card : ℝ) = (j:ℝ) - i := by
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h), Int.cast_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, c, ← H_sub n ω h]
  unfold scaledH
  ring

lemma increment_char (p t : ℝ) (n : ℕ) (i j : ℤ) (h : i ≤ j) :
    charFun ((law p).map (fun ω => scaledH n ω j - scaledH n ω i)) t =
      charFun (centered (drift p n)) (t / height n) ^ (Finset.Ico i j).card := by
  let X := fun k : ℤ => fun ω : Sample => ω (n,k) - 1
  have hI := H_indep p n
  simp only [H_diff] at hI
  have hi : iIndepFun X (law p) :=
    hI.comp (fun _ x => x-1) fun _ => by fun_prop
  have hm (k : ℤ) : Measurable (X k) := by unfold X; fun_prop
  have hl (k : ℤ) : (law p).map (X k) = centered (drift p n) := by
    have he := (H_law p n k).map_eq
    simp only [H_diff] at he
    change (law p).map ((fun x : ℝ => x-1) ∘ fun ω : Sample => ω (n,k)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), he]
    rfl
  let A := Finset.Ico i j
  have m : AEMeasurable (fun ω => ∑ k ∈ A, X k ω) (law p) :=
    Finset.aemeasurable_fun_sum _ fun k _ => (hm k).aemeasurable
  simp_rw [increment n i j h]
  rw [charFun_map_mul_comp m, (hi.restrict A).charFun_map_fun_finsetSum_eq_prod
    (fun k _ => (hm k).aemeasurable)]
  simp only [hl, Finset.prod_const, Pi.pow_apply, div_eq_inv_mul, A]

variable {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q] {B : S → ℝ → ℝ}

omit [IsProbabilityMeasure Q] in
lemma brownian_char (hb : LineBrownian Q 2 B) (p t : ℝ) {x y : ℝ} (h : x ≤ y) :
    charFun (Q.map (fun ω => (B ω y + p*y) - (B ω x + p*x))) t =
      cexp (((y-x:ℝ) : ℂ) * exponent p t) := by
  have he : (fun ω => (B ω y + p*y) - (B ω x + p*x)) =
      (· + p*(y-x)) ∘ (fun ω => B ω y - B ω x) := by funext ω; simp; ring
  have hm := hb.measurable
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_add_const,
    (hb.gaussian x y h).map_eq, charFun_gaussianReal, ← Complex.exp_add, Real.inner_apply]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (sub_nonneg.mpr h)]
  push_cast
  unfold exponent
  ring_nf

lemma increment_limit (hb : LineBrownian Q 2 B) (p : ℝ) {x y : ℝ} (h : x ≤ y)
    (i j : ℕ → ℤ) (hij : ∀ n, i n ≤ j n)
    (hlen : Tendsto (fun n => ((j n : ℝ) - i n) / width n) atTop (𝓝 (y-x))) :
    TendstoInDistribution (fun n ω => scaledH n ω (j n) - scaledH n ω (i n))
      atTop (fun ω => (B ω y + p*y) - (B ω x + p*x)) (fun _ => law p) Q where
  forall_aemeasurable n := by
    have := scaledH_meas n
    exact Measurable.aemeasurable (by fun_prop)
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    change Tendsto (fun n => charFun ((law p).map (fun ω =>
      scaledH n ω (j n) - scaledH n ω (i n))) t) atTop
      (𝓝 (charFun (Q.map (fun ω => (B ω y + p*y) - (B ω x + p*x))) t))
    simp_rw [fun n => increment_char p t n _ _ (hij n), brownian_char hb p t h]
    refine char_pow_limit _ _ _ _ (hlen.congr fun n => ?_)
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hij n)), Int.cast_sub]
  aemeasurable_limit := by
    have := hb.measurable
    exact Measurable.aemeasurable (by fun_prop)

end TetrominoDeposition.Goe.Geo.Tilt
