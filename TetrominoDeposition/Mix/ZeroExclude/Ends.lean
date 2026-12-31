/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, step 2: a stationary law at one end of the
affine piece gives a random variable Y of mean zero that bounds the rewards of the paths. The
average over the stationary profile is taken first.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Stop
public import TetrominoDeposition.Mix.ZeroStationaryTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.ZeroExclude

open Graphical ZeroTails ZeroRays

variable {S : Type*} [MeasurableSpace S]

/-- What the end law at the slope b + θ gives. The paths go from an output to a site at the cut
0. Below: every path to the output 0. Above: all paths in a box, up to a small mean error. -/
structure Potential (g : ℝ → ℝ) (P : Measure S) (N : S → Counts) (W : S → Noise) (b ν θ : ℝ)
    (Y : Time → S → ℝ) : Prop where
  int : ∀ T, Integrable (Y T) P
  mean : ∀ T, ∫ ω, Y T ω ∂P = 0
  below : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ T, ∀ᵐ ω ∂P, ∀ x q, Hop (N ω) (W ω) 0 T 0 x q →
    rew g b 0 T 0 x q + θ * dis ν 0 T 0 x - ε * |dis ν 0 T 0 x| - C ≤ Y T ω
  above : ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∀ T, ∃ ρ : S → ℝ,
    Integrable ρ P ∧ ∫ ω, ρ ω ∂P ≤ ε * D ∧ (∀ ω, 0 ≤ ρ ω) ∧
      ∀ᵐ ω ∂P, ∀ (y x : ℤ) (q : ℝ), Hop (N ω) (W ω) 0 T y x q → |(y : ℝ)| ≤ A * D →
        |(x : ℝ) - ν * T| ≤ A * D → rew g b 0 T y x q + θ * dis ν 0 T y x ≤ Y T ω + ρ ω

section Combine

variable {g : ℝ → ℝ} {P : Measure S} {N : S → Counts} {W : S → Noise} {b ν θ₁ θ₂ : ℝ}
  {Y₁ Y₂ : Time → S → ℝ}

/-- Slopes between two ends. -/
theorem Potential.combine (h₁ : Potential g P N W b ν θ₁ Y₁) (h₂ : Potential g P N W b ν θ₂ Y₂)
    {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    Potential g P N W b ν (l * θ₁ + (1 - l) * θ₂) fun T ω => l * Y₁ T ω + (1 - l) * Y₂ T ω := by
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

/-! ### The profile -/

/-- The largest size of a profile on [-m,m]. -/
def span (m : ℕ) (p : Profile ℝ) : ℝ := ⨆ j : Finset.Icc (-(m:ℤ)) m, |p j|

lemma le_span {m : ℕ} (p : Profile ℝ) {j : ℤ} (hj : |j| ≤ m) : |p j| ≤ span m p := by
  have hm : j ∈ Finset.Icc (-(m:ℤ)) m := Finset.mem_Icc.mpr (abs_le.mp hj)
  exact le_ciSup (f := fun j : Finset.Icc (-(m:ℤ)) m => |p j|) (Set.finite_range _).bddAbove ⟨j,hm⟩

lemma span_nonneg (m : ℕ) (p : Profile ℝ) : 0 ≤ span m p :=
  (abs_nonneg _).trans (le_span p (j := 0) (by simp))

section Growth

variable {μ : Measure (Profile ℝ)} (sm : Speed.SpatialMean μ)

include sm in
/-- The mean of the span grows slower than its length. -/
lemma span_mean {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    ∫ p, span m p ∂μ ≤ ε * m + C := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (sm.2.eventually_lt_const hε)
  have mono (m : ℕ) (hm : m ≤ M + 1) : ∫ p, span m p ∂μ ≤ ∫ p, span (M+1) p ∂μ := by
    refine integral_mono (sm.1 m) (sm.1 (M+1)) fun p => ?_
    have : Nonempty (Finset.Icc (-(m:ℤ)) m) := ⟨⟨0,by simp⟩⟩
    refine ciSup_le fun j => le_span p ?_
    have := Finset.mem_Icc.mp j.2
    rw [abs_le]
    push_cast
    constructor <;> omega
  refine ⟨∫ p, span (M+1) p ∂μ,integral_nonneg fun p => span_nonneg _ p,fun m => ?_⟩
  rcases le_total m (M+1) with hm | hm
  · exact (mono m hm).trans (le_add_of_nonneg_left (by positivity))
  · have hp : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_pos M).trans_le hm
    have := (div_lt_iff₀ hp).mp (hM m (by omega))
    exact this.le.trans (le_add_of_nonneg_right (integral_nonneg fun p => span_nonneg _ p))

include sm in
/-- The same for one site. -/
lemma site_mean {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ (∀ m : ℕ,
    ∫ p, span m p ∂μ ≤ ε * m + C) ∧ ∀ j : ℤ, (∫ p, |p j| ∂μ) ≤ ε * |(j : ℝ)| + C := by
  obtain ⟨C,hC,use⟩ := span_mean sm hε
  refine ⟨C,hC,use,fun j => ?_⟩
  have := use j.natAbs
  rw [Nat.cast_natAbs, Int.cast_abs] at this
  refine le_trans ?_ this
  exact integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) (sm.1 j.natAbs)
    (ae_of_all _ fun p => le_span p (by simp))

end Growth

/-! ### One end -/

/-- A path bounds the evolution of a profile from below. -/
lemma le_evolve {n : Counts} (hn : good n) (w : Noise) (v : ℝ) (T : Time) (f : Profile ℝ) {y x : ℤ}
    {q : ℝ} (h : Hop n w 0 T y x q) : f x + v * x + q - v * y ≤ evolveAt n w v T f y := by
  obtain ⟨p,hp,e₁,e₂⟩ := hop_mem.mp h
  have := (best_greatest hn w (fun i => f i + v * i) y 0 T).2.2 (mem_image_of_mem _ hp)
  rw [e₁, e₂] at this
  have e : best n w (fun i => f i + v * i) y 0 T = evolve n w T (fun i => f i + v * i) y := by
    rw [evolve, Real.toNNReal_coe, best]
  rw [evolveAt, ← e]
  linarith

section One

variable {g : ℝ → ℝ} {P : Measure S} [IsProbabilityMeasure P] {N : S → Counts} {W : S → Noise}
  {b ν v : ℝ} {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ]

/-- The gain at 0 of the evolution, measured from the profile at the site below the line. -/
def gain (g : ℝ → ℝ) (N : S → Counts) (W : S → Noise) (ν v : ℝ) (T : Time) (z : Profile ℝ × S) :
    ℝ := evolveAt (N z.2) (W z.2) v T z.1 0 - z.1 0 - T * g v - z.1 ⌊ν * T⌋

lemma gain_int (hs : SlopeInvariant g P N W v μ) (T : Time) :
    Integrable (gain g N W ν v T) (μ.prod P) :=
  (((hs.2 T T.2).2 0).1.sub (integrable_const _)).sub ((hs.1 _).1.comp_fst P)

lemma gain_mean (hs : SlopeInvariant g P N W v μ) (T : Time) :
    ∫ z, gain g N W ν v T z ∂μ.prod P = 0 := by
  have i₁ := ((hs.2 T T.2).2 0).1
  have i₂ := (hs.1 ⌊ν * T⌋).1.comp_fst P
  unfold gain
  have h₁ := integral_sub i₁ (integrable_const (T * g v))
  have h₂ := integral_sub (i₁.sub (integrable_const (T * g v))) i₂
  simp only [Pi.sub_apply] at h₁ h₂
  rw [h₂, h₁, ((hs.2 T T.2).2 0).2, integral_fun_fst (fun p : Profile ℝ => p ⌊ν * T⌋), (hs.1 _).2.1]
  simp

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
/-- The increment of a stationary profile has the law of one height. -/
lemma shift_mean (hs : SlopeInvariant g P N W v μ) (x y : ℤ) :
    Integrable (fun p : Profile ℝ => |p x - p y|) μ ∧
      ∫ p, |p x - p y| ∂μ = ∫ p, |p (x - y)| ∂μ := by
  have h := (hs.1 y).2.2
  have e : (fun p : Profile ℝ => |p x - p y|) =
      (fun p : Profile ℝ => |p (x - y)|) ∘ fun p => Ages.repin (shift y p) := by
    funext p
    simp [Ages.repin, shift]
  have hm : AEStronglyMeasurable (fun p : Profile ℝ => |p (x - y)|)
      (μ.map fun p => Ages.repin (shift y p)) := by
    exact (continuous_abs.measurable.comp (measurable_pi_apply (x - y))).aestronglyMeasurable
  refine ⟨((hs.1 x).1.sub (hs.1 y).1).abs,?_⟩
  rw [e]
  exact (integral_map h.aemeasurable hm).symm.trans (by rw [h.map_eq])

/-- **One end.** -/
theorem potential_end (hc : BrownianClocks P N W) (hs : SlopeInvariant g P N W v μ)
    (sm : Speed.SpatialMean μ) (pin : ∀ᵐ p ∂μ, p 0 = 0) (hv : g v = g b + ν * (v - b)) :
    Potential g P N W b ν (v - b) fun T ω => ∫ p, gain g N W ν v T (p,ω) ∂μ := by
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
  refine ⟨fun T => (gain_int hs T).integral_prod_right,fun T => ?_,fun ε hε => ?_,
    fun A hA ε hε => ?_⟩
  · rw [← gain_mean (ν := ν) hs T, integral_prod_symm _ (gain_int hs T)]
  · obtain ⟨C,hC,-,use⟩ := site_mean sm hε
    refine ⟨C + ε,by positivity,fun T => ?_⟩
    filter_upwards [paths_good hc,(gain_int (ν := ν) hs T).prod_left_ae] with ω hω hi x q hx
    have key : ∫ p, (rew g b 0 T 0 x q + (v - b) * dis ν 0 T 0 x - |p x - p ⌊ν * T⌋|) ∂μ ≤
        ∫ p, gain g N W ν v T (p,ω) ∂μ := by
      refine integral_mono_ae ((integrable_const _).sub (shift_mean hs _ _).1) hi ?_
      filter_upwards [pin] with p hp
      have h₁ := le_evolve hω.1 (W ω) v T p hx
      have h₂ := le_abs_self (p ⌊ν * T⌋ - p x)
      rw [abs_sub_comm] at h₂
      simp only [gain, hp, line]
      push_cast at h₁ ⊢
      linarith
    rw [integral_sub (integrable_const _) (shift_mean hs _ _).1, (shift_mean hs _ _).2] at key
    simp only [integral_const, probReal_univ, one_smul] at key
    have h₃ := use (x - ⌊ν * T⌋)
    have h₄ := mul_le_mul_of_nonneg_left (near T x) hε.le
    have e : dis ν 0 T 0 x = x - ν * T := by simp [dis]
    rw [e] at key ⊢
    linarith
  · obtain ⟨C,hC,wide,use⟩ := site_mean sm (show 0 < ε / (4 * (A + 1)) by positivity)
    let κ := ε / (4 * (A + 1))
    have hκ : 0 < κ := by positivity
    refine ⟨max 1 ((4 * κ + 4 * C) / ε),fun D hD T => ?_⟩
    have hD1 : 1 ≤ D := (le_max_left _ _).trans hD
    have hD2 : 4 * κ + 4 * C ≤ D * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hD)
    let m : ℕ := ⌈A * D⌉₊
    have hm : (m : ℝ) ≤ A * D + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have law := (hs.2 T T.2).1
    let R : Profile ℝ × S → ℝ := fun z => span m (Ages.repin (evolveAt (N z.2) (W z.2) v T z.1))
    have iR : Integrable R (μ.prod P) := by
      have := sm.1 m
      rw [← law.map_eq] at this
      exact this.comp_aemeasurable law.aemeasurable
    have mR : ∫ z, R z ∂μ.prod P = ∫ p, span m p ∂μ := by
      have h := sm.1 m
      rw [← law.map_eq] at h
      conv_rhs => rw [← law.map_eq]
      exact (integral_map law.aemeasurable h.aestronglyMeasurable).symm
    refine ⟨fun ω => ∫ p, R (p,ω) ∂μ + (κ * (A * D + 1) + C),
      iR.integral_prod_right.add (integrable_const _),?_,fun ω => ?_,?_⟩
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
    · filter_upwards [paths_good hc,(gain_int (ν := ν) hs T).prod_left_ae,iR.prod_left_ae]
        with ω hω hi hR y x q hq hy hx
      have key : ∫ p, (rew g b 0 T y x q + (v - b) * dis ν 0 T y x - |p x - p ⌊ν * T⌋|) ∂μ ≤
          ∫ p, (gain g N W ν v T (p,ω) + R (p,ω)) ∂μ := by
        refine integral_mono_ae ((integrable_const _).sub (shift_mean hs _ _).1) (hi.add hR) ?_
        filter_upwards [pin] with p hp
        have h₁ := le_evolve hω.1 (W ω) v T p hq
        have h₂ := le_abs_self (p ⌊ν * T⌋ - p x)
        rw [abs_sub_comm] at h₂
        have hy' : |y| ≤ (m : ℤ) := by
          have : (|y| : ℝ) ≤ m := hy.trans (Nat.le_ceil _)
          exact_mod_cast this
        have h₃ := (le_abs_self _).trans
          (le_span (Ages.repin (evolveAt (N ω) (W ω) v T p)) hy')
        simp only [Ages.repin] at h₃
        simp only [gain, hp, line, R]
        linarith
      rw [integral_sub (integrable_const _) (shift_mean hs _ _).1, (shift_mean hs _ _).2,
        integral_add hi hR] at key
      simp only [integral_const, probReal_univ, one_smul] at key
      have h₃ := use (x - ⌊ν * T⌋)
      have h₄ := mul_le_mul_of_nonneg_left ((near T x).trans (add_le_add_left hx 1)) hκ.le
      change _ ≤ κ * _ + C at h₃
      linarith

end One

end TetrominoDeposition.Mix.ZeroExclude
