/-
Le Chen. Proof of `ScoreLimits`: from fixed clocks to random clocks, whose law is the same for all
fractions, and from bounded functions to functions of polynomial growth.
-/
module

public import TetrominoDeposition.Mix.Frac.FixedClocks
public import TetrominoDeposition.Mix.Frac.Model
public import TetrominoDeposition.Mix.Frac.Moment
import TetrominoDeposition.Graphical.Depth
import TetrominoDeposition.Cell.QuietCut
import TetrominoDeposition.Cell.Products
import TetrominoDeposition.Cell.Sites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Frac

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a r : ℝ} {N : Ω → Counts}
  {W : Ω → Noise} {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {N' : Ω' → Counts}
  {m : ℕ} {F : (Fin m → ℝ) → ℝ}

/-- The score is read by a measurable function of clocks and noise. -/
lemma value_read (r v : ℝ) (y : ℤ) (s : Time) : ∃ R : Counts × Noise → ℝ, Measurable R ∧
    ∀ n, good n → ∀ w : Noise, (∀ i, IsCadlag (w i)) → value r n w v y s = R (n,w) := by
  obtain ⟨U,hU,use⟩ := noiseConstruction r
  refine ⟨fun z => U (z.1,z.2,fun x => v * (x : ℝ)) y s - v * y,?_,fun n hn w hw =>
    (path_value hn hw (use n hn w hw _).1 y s).symm⟩
  exact ((hU y s).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).sub_const _

/-- All rate-one clocks have one law. -/
lemma clock_law [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : RateOne P N)
    (h' : RateOne Q N') : P.map N = Q.map N' :=
  (independent_family h.2.2.1 h'.2.2.1 (fun _ => h.1.eval) (fun _ => h'.1.eval)
    fun i => site_law h h' i i).map_eq

/-- The mean over clocks and noise is the mean over any rate-one clocks of the mean for fixed
clocks. -/
theorem mean_split [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : StickyNoise P N W)
    (h' : RateOne Q N') (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) (r : ℝ)
    (v : Fin m → ℝ) (y : Fin m → ℤ) (s : Time) :
    AEStronglyMeasurable (fun ω' =>
      ∫ ω, F (fun j => value r (N' ω') (W ω) (v j) (y j) s) ∂P) Q ∧
    ∫ ω, F (fun j => value r (N ω) (W ω) (v j) (y j) s) ∂P =
      ∫ ω', (∫ ω, F (fun j => value r (N' ω') (W ω) (v j) (y j) s) ∂P) ∂Q := by
  choose R hR e using fun j => value_read r (v j) (y j) s
  let g : Counts × Noise → ℝ := fun z => F fun j => R j z
  have hg : Measurable g := hF.measurable.comp (Measurable.of_eval hR)
  have hW := h.measurable
  have hN := h.clocks.1
  have : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).mpr inferInstance
  let Φ : Counts → ℝ := fun n => ∫ w, g (n,w) ∂(P.map W)
  have hΦ : StronglyMeasurable Φ := hg.stronglyMeasurable.integral_prod_right'
  have inner : ∀ᵐ ω' ∂Q, Φ (N' ω') =
      ∫ ω, F (fun j => value r (N' ω') (W ω) (v j) (y j) s) ∂P := by
    filter_upwards [(depth_and_good (N := N') (P := Q) h').2] with ω' hn
    change ∫ w, g (N' ω',w) ∂(P.map W) = _
    have hc : Measurable fun w : Noise => g (N' ω',w) :=
      hg.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hW.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [h.cadlag] with ω hw
    exact congrArg F (funext fun j => (e j _ hn _ hw).symm)
  refine ⟨(hΦ.measurable.comp h'.1).aestronglyMeasurable.congr inner,?_⟩
  rw [← integral_congr_ae inner]
  calc ∫ ω, F (fun j => value r (N ω) (W ω) (v j) (y j) s) ∂P
      = ∫ ω, g (N ω,W ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h.cadlag, (depth_and_good (N := N) (P := P) h.clocks).2] with ω hw hn
        exact congrArg F (funext fun j => e j _ hn _ hw)
    _ = ∫ z, g z ∂(P.map fun ω => (N ω,W ω)) :=
        (integral_map (hN.prodMk hW).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ z, g z ∂((P.map N).prod (P.map W)) := by
        rw [h.indep.map_prod_eq_prod_map_map hN.aemeasurable hW.aemeasurable]
    _ = ∫ n, Φ n ∂(P.map N) := by
        refine integral_prod _ (Integrable.of_bound hg.aestronglyMeasurable C ?_)
        exact ae_of_all _ fun z => hC _
    _ = ∫ n, Φ n ∂(Q.map N') := by rw [clock_law h.clocks h']
    _ = _ := integral_map h'.1.aemeasurable hΦ.aestronglyMeasurable

/-- The exponential of one score is integrable, with the uniform bound. -/
lemma exp_value [IsProbabilityMeasure P] (h1 : a ≤ 1) (h : MixNoise a P N W)
    (v : ℝ) (y : ℤ) (s : Time) :
    AEMeasurable (fun ω => value √a (N ω) (W ω) v y s) P ∧
    Integrable (fun ω => Real.exp |value √a (N ω) (W ω) v y s|) P ∧
      ∫ ω, Real.exp |value √a (N ω) (W ω) v y s| ∂P ≤ expBound v s := by
  obtain ⟨R,hR,e⟩ := value_read √a v y s
  have hm : AEMeasurable (fun ω => value √a (N ω) (W ω) v y s) P := by
    refine ⟨_,hR.comp (h.clocks.1.prodMk h.measurable),?_⟩
    filter_upwards [h.cadlag, (depth_and_good (N := N) (P := P) h.clocks).2] with ω hw hn
    exact e _ hn _ hw
  have hE : AEStronglyMeasurable (fun ω => Real.exp |value √a (N ω) (W ω) v y s|) P :=
    ((by fun_prop : Continuous fun x : ℝ => Real.exp |x|).measurable.comp_aemeasurable
      hm).aestronglyMeasurable
  have hp : 0 ≤ᵐ[P] fun ω => Real.exp |value √a (N ω) (W ω) v y s| :=
    ae_of_all _ fun _ => (Real.exp_pos _).le
  have hb := value_moment h1 h v y s
  have hi : Integrable (fun ω => Real.exp |value √a (N ω) (W ω) v y s|) P :=
    (lintegral_ofReal_ne_top_iff_integrable hE hp).mp (hb.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hm,hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by unfold expBound; positivity)).mp hb

/-- The bound of the second moment of a function of polynomial growth. -/
def sqBound (C : ℝ) (p : ℕ) (v : Fin m → ℝ) (s : Time) : ℝ :=
  C ^ 2 * ((2 * p).factorial * Real.exp 1) * (1 + ∑ j, expBound (v j) s)

/-- The function of the scores is integrable, and cutting it off costs little, uniformly. -/
lemma growth_value [IsProbabilityMeasure P] (h1 : a ≤ 1) (h : MixNoise a P N W)
    (hF : Continuous F) {C : ℝ} {p : ℕ} (hC : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ p)
    (v : Fin m → ℝ) (y : Fin m → ℤ) (s : Time) :
    Integrable (fun ω => F fun j => value √a (N ω) (W ω) (v j) (y j) s) P ∧
    ∀ K, 0 < K → |(∫ ω, F (fun j => value √a (N ω) (W ω) (v j) (y j) s) ∂P) -
      ∫ ω, max (-K) (min K (F fun j => value √a (N ω) (W ω) (v j) (y j) s)) ∂P| ≤
        sqBound C p v s / K := by
  have he (j : Fin m) := exp_value h1 h (v j) (y j) s
  let X : Ω → ℝ := fun ω => F fun j => value √a (N ω) (W ω) (v j) (y j) s
  have hX : AEStronglyMeasurable X P :=
    (hF.measurable.comp_aemeasurable (AEMeasurable.of_eval fun j => (he j).1))
      |>.aestronglyMeasurable
  have hE : Integrable (fun ω => 1 + ∑ j, Real.exp |value √a (N ω) (W ω) (v j) (y j) s|) P :=
    (integrable_const 1).add (integrable_finsetSum _ fun j _ => (he j).2.1)
  have hD := hE.const_mul (C ^ 2 * ((2 * p).factorial * Real.exp 1))
  have hsq : Integrable (fun ω => X ω ^ 2) P := by
    refine hD.mono' (hX.pow 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact growth_sq hC _
  have hb : ∫ ω, X ω ^ 2 ∂P ≤ sqBound C p v s := by
    refine (integral_mono hsq hD fun ω => growth_sq hC _).trans ?_
    rw [integral_const_mul, integral_add (integrable_const 1)
      (integrable_finsetSum _ fun j _ => (he j).2.1), integral_finsetSum _ fun j _ => (he j).2.1,
      integral_const, probReal_univ, one_smul, sqBound]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => (he j).2.2)
  have hi : Integrable X P := ((memLp_two_iff_integrable_sq hX).mpr hsq).integrable one_le_two
  refine ⟨hi,fun K hK => ?_⟩
  have hc : Integrable (fun ω => max (-K) (min K (X ω))) P := by
    refine Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ => max (-K) (min K x))
      |>.comp_aestronglyMeasurable hX) K (ae_of_all _ fun ω => ?_)
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  change |(∫ ω, X ω ∂P) - ∫ ω, max (-K) (min K (X ω)) ∂P| ≤ _
  rw [← integral_sub hi hc]
  calc _ ≤ ∫ ω, |X ω - max (-K) (min K (X ω))| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, X ω ^ 2 / K ∂P := integral_mono (hi.sub hc).abs (hsq.div_const K)
        fun ω => cut_error hK _
    _ = (∫ ω, X ω ^ 2 ∂P) / K := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right hb hK.le

section limit

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {N : ∀ k, Ω k → Counts} {W : ∀ k, Ω k → Noise} {a : ℕ → ℝ}
  [IsProbabilityMeasure Q] {W' : Ω' → Noise} {b : ℝ}

/-- The limit for bounded continuous functions of the scores. -/
theorem bounded_limit (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) (hab : Tendsto a atTop (𝓝 b))
    (h : ∀ k, MixNoise (a k) (P k) (N k) (W k)) (h' : MixNoise b Q N' W') (v : Fin m → ℝ)
    (y : Fin m → ℤ) (s : Time) (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    Tendsto (fun k => ∫ ω, F (fun j => value √(a k) (N k ω) (W k ω) (v j) (y j) s) ∂P k) atTop
      (𝓝 (∫ ω, F (fun j => value √b (N' ω) (W' ω) (v j) (y j) s) ∂Q)) := by
  have sp (k : ℕ) := mean_split (h k).toStickyNoise h'.clocks hF hC √(a k) v y s
  rw [(mean_split h'.toStickyNoise h'.clocks hF hC √b v y s).2]
  simp only [(sp _).2]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => (sp k).1)
    (integrable_const C) (fun k => ae_of_all _ fun ω' => ?_) ?_
  · have := norm_integral_le_of_norm_le_const (μ := P k) (C := C)
      (f := fun ω => F fun j => value √(a k) (N' ω') (W k ω) (v j) (y j) s)
      (ae_of_all _ fun ω => hC _)
    simpa using this
  · filter_upwards [(depth_and_good (N := N') (P := Q) h'.clocks).2,
      ae_all_iff.mpr fun i => quiet_at h'.clocks i s] with ω' hn hq
    exact clocks_limit h0 h1 hab h h' hn hq v y hF hC

/-- The limit for continuous functions of polynomial growth. -/
theorem growth_limit (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) (hab : Tendsto a atTop (𝓝 b))
    (h : ∀ k, MixNoise (a k) (P k) (N k) (W k)) (h' : MixNoise b Q N' W') (v : Fin m → ℝ)
    (y : Fin m → ℤ) (s : Time) (hF : Continuous F) {C : ℝ} {p : ℕ}
    (hC : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ p) :
    Tendsto (fun k => ∫ ω, F (fun j => value √(a k) (N k ω) (W k ω) (v j) (y j) s) ∂P k) atTop
      (𝓝 (∫ ω, F (fun j => value √b (N' ω) (W' ω) (v j) (y j) s) ∂Q)) := by
  have b1 : b ≤ 1 := le_of_tendsto' hab h1
  refine tendsto_of_cut (B := sqBound C p v s) (fun K hK => ?_)
    (fun K hK k => (growth_value (h1 k) (h k) hF hC v y s).2 K hK)
    (growth_value b1 h' hF hC v y s).2
  exact bounded_limit h0 h1 hab h h' v y s (F := fun x => max (-K) (min K (F x)))
    (by fun_prop) (C := K) fun x =>
      abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

end limit

/-- **The first clause of E3.** -/
theorem scoreLimits.{u} : ScoreLimits.{u} := by
  intro α β hαβ S _ P _ G hG S' _ Q _ G' hG' m v y s F hF ⟨C,p,hC⟩
  choose N W hM hV using fun k => field_model (hG k)
  obtain ⟨N',W',hM',hV'⟩ := field_model hG'
  have h0 (k : ℕ) : 0 ≤ (α k : ℝ) := (α k).2.1
  have h1 (k : ℕ) : (α k : ℝ) ≤ 1 := (α k).2.2
  have hab : Tendsto (fun k => (α k : ℝ)) atTop (𝓝 (β : ℝ)) :=
    (continuous_subtypeVal.tendsto β).comp hαβ
  have eq (k : ℕ) : (fun ω => F fun i => G k ω (v i) (y i) s) =ᵐ[P k]
      fun ω => F fun i => value √(α k : ℝ) (N k ω) (W k ω) (v i) (y i) s := by
    filter_upwards [ae_all_iff.mpr fun i => hV k (v i)] with ω hω
    exact congrArg F (funext fun i => hω i _ _)
  have eq' : (fun ω => F fun i => G' ω (v i) (y i) s) =ᵐ[Q]
      fun ω => F fun i => value √(β : ℝ) (N' ω) (W' ω) (v i) (y i) s := by
    filter_upwards [ae_all_iff.mpr fun i => hV' (v i)] with ω hω
    exact congrArg F (funext fun i => hω i _ _)
  have g (k : ℕ) := growth_value (h1 k) (hM k) hF hC v y s
  have g' := growth_value β.2.2 hM' hF hC v y s
  refine ⟨fun k => (integrable_congr (eq k)).mpr (g k).1,(integrable_congr eq').mpr g'.1,?_⟩
  rw [integral_congr_ae eq']
  refine Tendsto.congr (fun k => (integral_congr_ae (eq k)).symm) ?_
  exact growth_limit h0 h1 hab hM hM' v y s hF hC

end TetrominoDeposition.Mix.Frac
