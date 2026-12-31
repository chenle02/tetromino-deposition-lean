/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium), part D3. The invariant law at one end of the
affine piece gives a random variable Y of mean zero that bounds the rewards of the paths. The
average over the profile is taken first. The slope is taken off the profile here. The argument
is that of `Mix.ZeroExclude.Ends`. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.RayExclude.Walks
public import TetrominoDeposition.Sh.AnchorAttainedTarget
public import TetrominoDeposition.Mix.ZeroExclude.Ends
public import TetrominoDeposition.Mix.ZeroAssembly

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.RayExclude

open Graphical Cell Ages
open Mix.ZeroTails (rew dis)
open Mix.ZeroExclude (le_span span_nonneg site_mean)

universe u

/-- What the end law at the slope b + θ gives. Below: every path to the output 0. Above: all paths
in a box, up to a small mean error. -/
structure Potential {S : Type*} [MeasurableSpace S] (g : ℝ → ℝ) (P : Measure S) (N : S → Counts)
    (b ν θ : ℝ) (Y : Time → S → ℝ) : Prop where
  int : ∀ T, Integrable (Y T) P
  mean : ∀ T, ∫ ω, Y T ω ∂P = 0
  below : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ T, ∀ᵐ ω ∂P, ∀ x q, Hop (N ω) 0 T 0 x q →
    rew g b 0 T 0 x q + θ * dis ν 0 T 0 x - ε * |dis ν 0 T 0 x| - C ≤ Y T ω
  above : ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∀ T, ∃ ρ : S → ℝ,
    Integrable ρ P ∧ ∫ ω, ρ ω ∂P ≤ ε * D ∧ (∀ ω, 0 ≤ ρ ω) ∧
      ∀ᵐ ω ∂P, ∀ (y x : ℤ) (q : ℝ), Hop (N ω) 0 T y x q → |(y : ℝ)| ≤ A * D →
        |(x : ℝ) - ν * T| ≤ A * D → rew g b 0 T y x q + θ * dis ν 0 T y x ≤ Y T ω + ρ ω

section Combine

variable {S : Type*} [MeasurableSpace S] {g : ℝ → ℝ} {P : Measure S} {N : S → Counts}
  {b ν θ₁ θ₂ : ℝ} {Y₁ Y₂ : Time → S → ℝ}

/-- Slopes between two ends. -/
theorem Potential.combine (h₁ : Potential g P N b ν θ₁ Y₁) (h₂ : Potential g P N b ν θ₂ Y₂)
    {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    Potential g P N b ν (l * θ₁ + (1 - l) * θ₂) fun T ω => l * Y₁ T ω + (1 - l) * Y₂ T ω := by
  have h1' : 0 ≤ 1 - l := sub_nonneg.mpr h1
  refine ⟨fun T => ((h₁.int T).const_mul l).add ((h₂.int T).const_mul _),fun T => ?_,
    fun ε hε => ?_,fun A hA ε hε => ?_⟩
  · rw [integral_add ((h₁.int T).const_mul l) ((h₂.int T).const_mul _), integral_const_mul,
      integral_const_mul, h₁.mean, h₂.mean]
    ring
  · obtain ⟨C₁,hC₁,use₁⟩ := h₁.below ε hε
    obtain ⟨C₂,hC₂,use₂⟩ := h₂.below ε hε
    refine ⟨l * C₁ + (1 - l) * C₂,by positivity,fun T => ?_⟩
    filter_upwards [use₁ T,use₂ T] with ω u₁ u₂ x q hx
    have e₁ := mul_le_mul_of_nonneg_left (u₁ x q hx) h0
    have e₂ := mul_le_mul_of_nonneg_left (u₂ x q hx) h1'
    linear_combination e₁ + e₂
  · obtain ⟨D₁,use₁⟩ := h₁.above A hA ε hε
    obtain ⟨D₂,use₂⟩ := h₂.above A hA ε hε
    refine ⟨max D₁ D₂,fun D hD T => ?_⟩
    obtain ⟨ρ₁,i₁,m₁,p₁,b₁⟩ := use₁ D ((le_max_left _ _).trans hD) T
    obtain ⟨ρ₂,i₂,m₂,p₂,b₂⟩ := use₂ D ((le_max_right _ _).trans hD) T
    refine ⟨fun ω => l * ρ₁ ω + (1 - l) * ρ₂ ω,(i₁.const_mul l).add (i₂.const_mul _),?_,
      fun ω => add_nonneg (mul_nonneg h0 (p₁ ω)) (mul_nonneg h1' (p₂ ω)),?_⟩
    · rw [integral_add (i₁.const_mul l) (i₂.const_mul _), integral_const_mul, integral_const_mul]
      have e₁ := mul_le_mul_of_nonneg_left m₁ h0
      have e₂ := mul_le_mul_of_nonneg_left m₂ h1'
      linear_combination e₁ + e₂
    · filter_upwards [b₁,b₂] with ω u₁ u₂ y x q hq hy hx
      have e₁ := mul_le_mul_of_nonneg_left (u₁ y x q hq hy hx) h0
      have e₂ := mul_le_mul_of_nonneg_left (u₂ y x q hq hy hx) h1'
      linear_combination e₁ + e₂

end Combine

/-! ### The profile without its slope -/

section Law

variable {μ : Measure (Profile ℝ)} {v : ℝ}

/-- The profile less the line of slope v. -/
def tilt (v : ℝ) (p : Profile ℝ) : Profile ℝ := fun j => p j - v * j

lemma tilt_meas (v : ℝ) : Measurable (tilt v) :=
  Measurable.of_eval fun j => (measurable_pi_apply j).sub_const _

lemma repin_step (p : Profile ℝ) (i j : ℤ) : repin (shift i p) j = p (j + i) - p i := by
  simp [repin, shift]

lemma tilt_step (v : ℝ) (p : Profile ℝ) (x y : ℤ) :
    tilt v (repin (shift y p)) (x - y) = tilt v p x - tilt v p y := by
  simp only [tilt, repin_step, sub_add_cancel]
  push_cast
  ring

/-- The mean height at a site is that of the line. -/
lemma height_mean (h : AnchorAttains.{u} v μ) (i : ℤ) : ∫ p, p i ∂μ = v * i := by
  obtain ⟨hμ, -, sh, co, av, -⟩ := h
  have add (i j : ℤ) : ∫ p, p (i + j) ∂μ = ∫ p, p i ∂μ + ∫ p, p j ∂μ := by
    have e : ∫ p, repin (shift j p) i ∂μ = ∫ p, p i ∂μ :=
      (sh j).integral_comp (f := fun p : Profile ℝ => p i)
        (measurable_pi_apply i).aestronglyMeasurable
    simp only [repin_step] at e
    rw [integral_sub (co _) (co _)] at e
    linarith
  let M : ℤ →+ ℝ := AddMonoidHom.mk' (fun i => ∫ p, p i ∂μ) add
  have lin (i : ℤ) : ∫ p, p i ∂μ = i * M 1 := by
    have := map_zsmul M i 1
    rw [smul_eq_mul, mul_one, zsmul_eq_mul] at this
    exact this
  have : |M 1 - v| = 0 := by
    refine le_antisymm (ge_of_tendsto av ?_) (abs_nonneg _)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have e : ∫ p, (p n / n - v) ∂μ = M 1 - v := by
      rw [integral_sub ((co n).div_const _) (integrable_const _), integral_div, lin]
      simp only [integral_const, probReal_univ, one_smul]
      push_cast
      field_simp
    rw [← e]
    exact abs_integral_le_integral_abs
  rw [lin, sub_eq_zero.mp (abs_eq_zero.mp this), mul_comm]

/-- The profile without its slope grows slower than its length. -/
lemma tilt_spatial (h : AnchorAttains.{u} v μ) : Speed.SpatialMean (μ.map (tilt v)) := by
  obtain ⟨hμ, pin, sh, co, av, -⟩ := h
  have m := tilt_meas v
  refine Mix.ZeroRays.spatial_mean ?_ (fun i => ?_) (fun i => ?_) ?_
  · rw [ae_map_iff m.aemeasurable (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    exact pin.mono fun p hp => by simp [tilt, hp]
  · have ms : Measurable fun p : Profile ℝ => repin (shift i p) :=
      Measurable.of_eval fun j => by simp only [repin_step]; fun_prop
    refine ⟨ms, ?_⟩
    rw [Measure.map_map ms m]
    have e : (fun p : Profile ℝ => repin (shift i p)) ∘ tilt v =
        tilt v ∘ fun p => repin (shift i p) := by
      funext p j
      simp only [comp_apply, repin_step, tilt]
      push_cast
      ring
    rw [e, ← Measure.map_map m ms, (sh i).map_eq]
  · exact (integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable m.aemeasurable).2
      ((co i).sub (integrable_const _))
  · refine av.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
    have hm : Measurable fun p : Profile ℝ => |p n| :=
      continuous_abs.measurable.comp (measurable_pi_apply _)
    rw [integral_map m.aemeasurable hm.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [tilt]
    rw [show p n / n - v = (n:ℝ)⁻¹ * (p n - v * ((n:ℤ):ℝ)) by push_cast; field_simp,
      abs_mul, abs_of_pos (inv_pos.2 hn')]

/-- The span and the heights without the slope, under the law itself. -/
lemma tilt_means (h : AnchorAttains.{u} v μ) :
    (∀ m, Integrable (fun p => Mix.ZeroExclude.span m (tilt v p)) μ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      (∀ m : ℕ, ∫ p, Mix.ZeroExclude.span m (tilt v p) ∂μ ≤ ε * m + C) ∧
      ∀ j : ℤ, (∫ p, |tilt v p j| ∂μ) ≤ ε * |(j : ℝ)| + C := by
  have sm := tilt_spatial h
  have m := tilt_meas v
  have ms (k : ℕ) : Measurable (Mix.ZeroExclude.span k) :=
    Measurable.iSup fun j => continuous_abs.measurable.comp (measurable_pi_apply _)
  refine ⟨fun k => (integrable_map_measure (ms k).aestronglyMeasurable m.aemeasurable).1 (sm.1 k),
    fun ε hε => ?_⟩
  obtain ⟨C, hC, wide, site⟩ := site_mean sm hε
  refine ⟨C, hC, fun k => ?_, fun j => ?_⟩
  · have := wide k
    rwa [integral_map m.aemeasurable (ms k).aestronglyMeasurable] at this
  · have hm : Measurable fun p : Profile ℝ => |p j| :=
      continuous_abs.measurable.comp (measurable_pi_apply _)
    have := site j
    rwa [integral_map m.aemeasurable hm.aestronglyMeasurable] at this

/-- The increment of the profile without its slope has the law of one height. -/
lemma tilt_shift (h : AnchorAttains.{u} v μ) (x y : ℤ) :
    Integrable (fun p : Profile ℝ => |tilt v p x - tilt v p y|) μ ∧
      ∫ p, |tilt v p x - tilt v p y| ∂μ = ∫ p, |tilt v p (x - y)| ∂μ := by
  obtain ⟨hμ, -, sh, co, -⟩ := h
  have i (j : ℤ) : Integrable (fun p : Profile ℝ => tilt v p j) μ :=
    (co j).sub (integrable_const _)
  refine ⟨((i x).sub (i y)).abs, ?_⟩
  simp only [← tilt_step]
  exact (sh y).integral_comp (f := fun p : Profile ℝ => |tilt v p (x - y)|)
    (continuous_abs.measurable.comp ((measurable_pi_apply (x - y)).comp
      (tilt_meas v))).aestronglyMeasurable

end Law

/-! ### One end -/

/-- A path bounds the flow of a profile from below. -/
lemma le_run {n : Counts} (hn : good n) (T : Time) (f : Profile ℝ) {y x : ℤ} {q : ℝ}
    (h : Hop n 0 T y x q) : f x + q ≤ run 1 n full 0 f T y := by
  obtain ⟨cs, h⟩ := h
  exact (run_max hn f).2 ⟨x, q, cs, h, rfl⟩

section One

variable {S : Type u} [MeasurableSpace S] {g : ℝ → ℝ} {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {b ν v : ℝ} {μ : Measure (Profile ℝ)}

/-- The gain at 0 of the flow, measured from the profile at the site below the line. -/
def gain (g : ℝ → ℝ) (N : S → Counts) (ν v : ℝ) (T : Time) (z : Profile ℝ × S) : ℝ :=
  run 1 (N z.2) full 0 z.1 T 0 - z.1 0 - T * g v - tilt v z.1 ⌊ν * T⌋

lemma gain_int (hc : Clocks P N) (h : AnchorAttains.{u} v μ) (hg : AnchorGain.{u} (g v) μ)
    (T : Time) : Integrable (gain g N ν v T) (μ.prod P) := by
  have := h.1
  exact ((hg S P N hc T 0).1.sub (integrable_const _)).sub
    (((h.2.2.2.1 _).sub (integrable_const _)).comp_fst P)

lemma gain_mean (hc : Clocks P N) (h : AnchorAttains.{u} v μ) (hg : AnchorGain.{u} (g v) μ)
    (T : Time) : ∫ z, gain g N ν v T z ∂μ.prod P = 0 := by
  have := h.1
  obtain ⟨i₁, m₁⟩ := hg S P N hc T 0
  have i₀ : Integrable (fun p : Profile ℝ => tilt v p ⌊ν * T⌋) μ :=
    (h.2.2.2.1 _).sub (integrable_const _)
  have m₀ : ∫ p, tilt v p ⌊ν * T⌋ ∂μ = 0 := by
    simp only [tilt]
    rw [integral_sub (h.2.2.2.1 _) (integrable_const _), height_mean h]
    simp
  unfold gain
  have h₁ := integral_sub i₁ (integrable_const (T * g v))
  have h₂ := integral_sub (i₁.sub (integrable_const (T * g v))) (i₀.comp_fst P)
  simp only [Pi.sub_apply] at h₁ h₂
  rw [h₂, h₁, m₁, integral_fun_fst (fun p : Profile ℝ => tilt v p ⌊ν * T⌋), m₀]
  simp

/-- **One end.** -/
theorem potential_end (hc : Clocks P N) (h : AnchorAttains.{u} v μ) (hg : AnchorGain.{u} (g v) μ)
    (hv : g v = g b + ν * (v - b)) :
    Potential g P N b ν (v - b) fun T ω => ∫ p, gain g N ν v T (p,ω) ∂μ := by
  have := h.1
  have pin := h.2.1
  obtain ⟨si, sm⟩ := tilt_means h
  have line (T : Time) (y x : ℤ) (q : ℝ) :
      rew g b 0 T y x q + (v - b) * dis ν 0 T y x = q + v * ((x : ℝ) - y) - T * g v := by
    simp only [rew, dis, NNReal.coe_zero, sub_zero, hv]
    ring
  have near (T : Time) (x : ℤ) : |((x - ⌊ν * T⌋ : ℤ) : ℝ)| ≤ |(x : ℝ) - ν * T| + 1 := by
    have h₁ := Int.floor_le (ν * (T : ℝ))
    have h₂ := Int.lt_floor_add_one (ν * (T : ℝ))
    push_cast
    calc |(x : ℝ) - ⌊ν * T⌋| ≤ |(x : ℝ) - ν * T| + |ν * T - ⌊ν * T⌋| := abs_sub_le _ _ _
      _ ≤ _ := by gcongr; rw [abs_le]; constructor <;> linarith
  refine ⟨fun T => (gain_int hc h hg T).integral_prod_right, fun T => ?_, fun ε hε => ?_,
    fun A hA ε hε => ?_⟩
  · rw [← gain_mean (ν := ν) hc h hg T, integral_prod_symm _ (gain_int hc h hg T)]
  · obtain ⟨C, hC, -, use⟩ := sm ε hε
    refine ⟨C + ε, by positivity, fun T => ?_⟩
    filter_upwards [search_event hc, (gain_int (ν := ν) hc h hg T).prod_left_ae]
      with ω hω hi x q hx
    have key : ∫ p, (rew g b 0 T 0 x q + (v - b) * dis ν 0 T 0 x -
        |tilt v p x - tilt v p ⌊ν * T⌋|) ∂μ ≤ ∫ p, gain g N ν v T (p,ω) ∂μ := by
      refine integral_mono_ae ((integrable_const _).sub (tilt_shift h _ _).1) hi ?_
      filter_upwards [pin] with p hp
      have h₁ := le_run hω.1 T p hx
      have h₂ := neg_abs_le (tilt v p x - tilt v p ⌊ν * T⌋)
      simp only [gain, hp, line, tilt] at h₂ ⊢
      push_cast at h₁ h₂ ⊢
      linarith
    rw [integral_sub (integrable_const _) (tilt_shift h _ _).1, (tilt_shift h _ _).2] at key
    simp only [integral_const, probReal_univ, one_smul] at key
    have h₃ := use (x - ⌊ν * T⌋)
    have h₄ := mul_le_mul_of_nonneg_left (near T x) hε.le
    have e : dis ν 0 T 0 x = x - ν * T := by simp [dis]
    rw [e] at key ⊢
    linarith
  · obtain ⟨C, hC, wide, use⟩ := sm (ε / (4 * (A + 1))) (by positivity)
    let κ := ε / (4 * (A + 1))
    have hκ : 0 < κ := by positivity
    refine ⟨max 1 ((4 * κ + 4 * C) / ε), fun D hD T => ?_⟩
    have hD1 : 1 ≤ D := (le_max_left _ _).trans hD
    have hD2 : 4 * κ + 4 * C ≤ D * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hD)
    let m : ℕ := ⌈A * D⌉₊
    have hm : (m : ℝ) ≤ A * D + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have law := h.2.2.2.2.2 S P N hc T
    let R : Profile ℝ × S → ℝ := fun z =>
      Mix.ZeroExclude.span m (tilt v (repin (run 1 (N z.2) full 0 z.1 T)))
    have iR : Integrable R (μ.prod P) := by
      have := si m
      rw [← law.map_eq] at this
      exact this.comp_aemeasurable law.aemeasurable
    have mR : ∫ z, R z ∂μ.prod P = ∫ p, Mix.ZeroExclude.span m (tilt v p) ∂μ := by
      have h := si m
      rw [← law.map_eq] at h
      conv_rhs => rw [← law.map_eq]
      exact (integral_map law.aemeasurable h.aestronglyMeasurable).symm
    refine ⟨fun ω => ∫ p, R (p,ω) ∂μ + (κ * (A * D + 1) + C),
      iR.integral_prod_right.add (integrable_const _), ?_, fun ω => ?_, ?_⟩
    · rw [integral_add iR.integral_prod_right (integrable_const _),
        ← integral_prod_symm _ iR, mR]
      simp only [integral_const, probReal_univ, one_smul]
      have h₁ := wide m
      have h₂ := mul_le_mul_of_nonneg_left hm hκ.le
      have h₃ : κ * (A * D) ≤ ε * D / 4 := by
        have : κ * (A + 1) = ε / 4 := by simp only [κ]; field_simp
        have h₄ : κ * (A * D) ≤ κ * (A + 1) * D := by nlinarith
        rw [this] at h₄; linarith
      change _ ≤ κ * m + C at h₁
      linarith
    · exact add_nonneg (integral_nonneg fun p => span_nonneg _ _) (by positivity)
    · filter_upwards [search_event hc, (gain_int (ν := ν) hc h hg T).prod_left_ae, iR.prod_left_ae]
        with ω hω hi hR y x q hq hy hx
      have key : ∫ p, (rew g b 0 T y x q + (v - b) * dis ν 0 T y x -
          |tilt v p x - tilt v p ⌊ν * T⌋|) ∂μ ≤ ∫ p, (gain g N ν v T (p,ω) + R (p,ω)) ∂μ := by
        refine integral_mono_ae ((integrable_const _).sub (tilt_shift h _ _).1) (hi.add hR) ?_
        filter_upwards [pin] with p hp
        have h₁ := le_run hω.1 T p hq
        have h₂ := neg_abs_le (tilt v p x - tilt v p ⌊ν * T⌋)
        have hy' : |y| ≤ (m : ℤ) := by
          have : (|y| : ℝ) ≤ m := hy.trans (Nat.le_ceil _)
          exact_mod_cast this
        have h₃ := (le_abs_self _).trans
          (le_span (tilt v (repin (run 1 (N ω) full 0 p T))) hy')
        have h₄ : tilt v (repin (run 1 (N ω) full 0 p T)) y =
            run 1 (N ω) full 0 p T y - run 1 (N ω) full 0 p T 0 - v * y := rfl
        rw [h₄] at h₃
        simp only [gain, hp, line, R, tilt] at h₂ h₃ ⊢
        linarith
      rw [integral_sub (integrable_const _) (tilt_shift h _ _).1, (tilt_shift h _ _).2,
        integral_add hi hR] at key
      simp only [integral_const, probReal_univ, one_smul] at key
      have h₃ := use (x - ⌊ν * T⌋)
      have h₄ := mul_le_mul_of_nonneg_left ((near T x).trans (add_le_add_left hx 1)) hκ.le
      change _ ≤ κ * _ + C at h₃
      linarith

end One

end TetrominoDeposition.Sh.RayExclude
