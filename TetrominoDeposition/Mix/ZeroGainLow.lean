/-
Le Chen. The mean gain under a local limit at fraction zero is at least t E g(v+A), where A is the
spatial average. For fixed inputs the best path from the line of slope v+a has one endpoint X, and
from a profile p the height is at least that of this path. The two L¹ averages of p control
p X - p i - A (X-i), so no maximal inequality is needed.
-/
module

public import TetrominoDeposition.Mix.ZeroGainAdd
public import TetrominoDeposition.Mix.ZeroGainLowTarget
public import TetrominoDeposition.Mix.ZeroRaysTarget
import TetrominoDeposition.Mix.ZeroTails.Moments
import TetrominoDeposition.Mix.ZeroTails.Scale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell Speed Ages ZeroScore

universe u

/-- The best path for the slope v+a gives a lower bound for the gain from every profile. -/
lemma follow {n : Counts} {w : Noise} (h : Regular n w) (v a : ℝ) (t : Time) (i : ℤ) :
    let G := fun u => straight n w u i 0 t
    ∃ X : ℤ, |(X : ℝ) - i| ≤ |G (v+a+1) - G (v+a)| + |G (v+a-1) - G (v+a)| ∧
      ∀ p : Profile ℝ, G (v+a) + (p X - p i) - a * ((X : ℝ) - i) ≤ riseAt v t i (p,(n,w)) := by
  intro G
  obtain ⟨z,hz,e⟩ := (ZeroTails.straight_greatest h.1 w (v+a) i 0 t).1
  dsimp only at e
  have top (u : ℝ) : z.2.2 + u * ((z.2.1 : ℝ) - i) ≤ G u :=
    (ZeroTails.straight_greatest h.1 w u i 0 t).2 (mem_image_of_mem _ hz)
  have e : z.2.2 + (v+a) * ((z.2.1 : ℝ) - i) = G (v+a) := e
  refine ⟨z.2.1,?_,fun p => ?_⟩
  · have h₁ := top (v+a+1)
    have h₂ := top (v+a-1)
    have h₃ := le_abs_self (G (v+a+1) - G (v+a))
    have h₄ := le_abs_self (G (v+a-1) - G (v+a))
    have h₅ := abs_nonneg (G (v+a+1) - G (v+a))
    have h₆ := abs_nonneg (G (v+a-1) - G (v+a))
    rw [abs_le]
    constructor <;> linarith
  · have := (reader_top h (fun j => p j + v * j) t i).2 (mem_image_of_mem _ hz)
    simp only [riseAt, stepAt]
    linarith

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise} {v : ℝ} {μ : Measure (Profile ℝ)} {g : ℝ → ℝ}

/-- The score is close to t g(u) in mean, for long times. -/
lemma score_near (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (u : ℝ) (i : ℤ) {ε : ℝ}
    (hε : 0 < ε) : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : Time, T₀ ≤ t →
      ∫ ω, |straight (N ω) (W ω) u i 0 t - t * g u| ∂P ≤ ε * t := by
  obtain ⟨C,hC,bound⟩ := ZeroTails.size_bound |u| (abs_nonneg u)
  obtain ⟨K,hK,root⟩ := ZeroTails.root_log
  obtain ⟨T₀,hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num)).eventually_ge_atTop (C * K / ε))
  refine ⟨max T₀ 1,le_max_right _ _,fun t ht => ?_⟩
  have t1 : (1 : ℝ) ≤ t := (le_max_right _ _).trans ht
  have t0 : (0 : ℝ) < t := by linarith
  have big := hT t ((le_max_left _ _).trans ht)
  rw [div_le_iff₀ hε] at big
  calc _ ≤ C * √(t * Real.log (2 + t)) := bound S P N W h g hg u le_rfl i t t t1 le_rfl
    _ ≤ C * (K * (t : ℝ) ^ ((5 : ℝ) / 8)) := by gcongr; exact root t t1
    _ = C * K * (t : ℝ) ^ ((5 : ℝ) / 8) := by ring
    _ ≤ (t : ℝ) ^ ((3 : ℝ) / 8) * ε * (t : ℝ) ^ ((5 : ℝ) / 8) := by gcongr
    _ = ε * ((t : ℝ) ^ ((3 : ℝ) / 8) * (t : ℝ) ^ ((5 : ℝ) / 8)) := by ring
    _ = ε * t := by
      rw [← Real.rpow_add t0,show (3 : ℝ) / 8 + 5 / 8 = 1 by norm_num,Real.rpow_one]

/-- A sequence with limit zero, times n, is at most ε n + C. -/
lemma slow {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n * a n ≤ ε * n + C := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds hε))
  refine ⟨∑ n ∈ Finset.range M, |(n : ℝ) * a n|,Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun n => ?_⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases lt_or_ge n M with hn | hn
  · have := Finset.single_le_sum (f := fun n : ℕ => |(n : ℝ) * a n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hn)
    have k := le_abs_self ((n : ℝ) * a n)
    nlinarith
  · have := mul_le_mul_of_nonneg_left (hM n hn).le n0
    have := Finset.sum_nonneg (s := Finset.range M) fun n _ => abs_nonneg ((n : ℝ) * a n)
    linarith

/-- The two one-sided averages bound the distance of the profile from the line of slope A. -/
lemma line_error [IsProbabilityMeasure μ] (hp : ∀ i : ℤ, Integrable (fun p : Profile ℝ => p i) μ)
    {A : Profile ℝ → ℝ} (hA : Integrable A μ)
    (right : Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p n - p 0) - A p| ∂μ) atTop (𝓝 0))
    (left : Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p 0 - p (-(n:ℤ))) - A p| ∂μ) atTop (𝓝 0))
    (i : ℤ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℤ,
      ∫ p, |p x - p i - A p * ((x : ℝ) - i)| ∂μ ≤ ε * |(x : ℝ) - i| + C := by
  obtain ⟨C₁,h₁,r⟩ := slow right hε
  obtain ⟨C₂,h₂,l⟩ := slow left hε
  let E : ℤ → Profile ℝ → ℝ := fun x p => |p x - p 0 - A p * x|
  have iE (x : ℤ) : Integrable (E x) μ := (((hp x).sub (hp 0)).sub (hA.mul_const _)).abs
  have zero (x : ℤ) : ∫ p, E x p ∂μ ≤ ε * |(x : ℝ)| + (C₁ + C₂) := by
    obtain ⟨n,rfl | rfl⟩ := x.eq_nat_or_neg
    · have e : ∫ p, E n p ∂μ = n * ∫ p, |(n:ℝ)⁻¹ * (p n - p 0) - A p| ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [E]
        · have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          change |p n - p 0 - A p * ((n : ℤ) : ℝ)| = n * |(n:ℝ)⁻¹ * (p n - p 0) - A p|
          have k : p n - p 0 - A p * ((n : ℤ) : ℝ) = n * ((n:ℝ)⁻¹ * (p n - p 0) - A p) := by
            push_cast; field_simp
          rw [k,abs_mul,abs_of_pos n0]
      have := r n
      rw [e,Int.cast_natCast,Nat.abs_cast]
      linarith
    · have e : ∫ p, E (-(n:ℤ)) p ∂μ = n * ∫ p, |(n:ℝ)⁻¹ * (p 0 - p (-(n:ℤ))) - A p| ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [E]
        · have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          change |p (-(n:ℤ)) - p 0 - A p * ((-(n : ℤ) : ℤ) : ℝ)| =
            n * |(n:ℝ)⁻¹ * (p 0 - p (-(n:ℤ))) - A p|
          have k : p (-(n:ℤ)) - p 0 - A p * ((-(n : ℤ) : ℤ) : ℝ) =
              -(n * ((n:ℝ)⁻¹ * (p 0 - p (-(n:ℤ))) - A p)) := by
            push_cast; field_simp; ring
          rw [k,abs_neg,abs_mul,abs_of_pos n0]
      have := l n
      rw [e,Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast]
      linarith
  have I0 : 0 ≤ ∫ p, E i p ∂μ := integral_nonneg fun _ => abs_nonneg _
  refine ⟨ε * |(i : ℝ)| + (C₁ + C₂) + ∫ p, E i p ∂μ,by positivity,fun x => ?_⟩
  have tri : ∫ p, |p x - p i - A p * ((x : ℝ) - i)| ∂μ ≤ ∫ p, (E x p + E i p) ∂μ := by
    refine integral_mono (((hp x).sub (hp i)).sub (hA.mul_const _)).abs ((iE x).add (iE i))
      fun p => ?_
    have := abs_sub (p x - p 0 - A p * x) (p i - p 0 - A p * i)
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  rw [integral_add (iE x) (iE i)] at tri
  have a : |(x : ℝ)| ≤ |(x : ℝ) - i| + |(i : ℝ)| := by
    simpa using abs_add_le ((x : ℝ) - i) i
  have := mul_le_mul_of_nonneg_left a hε.le
  linarith [zero x]

/-- g(v+A) is integrable. -/
lemma speed_average (hg : IsSpeed 0 g) [IsProbabilityMeasure μ] {A : Profile ℝ → ℝ}
    (hA : Integrable A μ) (v : ℝ) : Integrable (fun p => g (v + A p)) μ := by
  have lip := (speed_lip hg).1
  have cg : Continuous g := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using lip x y).continuous
  refine ((integrable_const |g v|).add hA.abs).mono'
    ((cg.comp (continuous_const.add continuous_id)).comp_aestronglyMeasurable
      hA.aestronglyMeasurable) (.of_forall fun p => ?_)
  have h₁ := lip (v + A p) v
  have h₂ := abs_sub_abs_le_abs_sub (g (v + A p)) (g v)
  rw [add_sub_cancel_left] at h₁
  rw [Real.norm_eq_abs]
  change _ ≤ |g v| + |A p|
  linarith

/-- **The gain in a long time.** -/
theorem gain_long (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    {A : Profile ℝ → ℝ} (hA : Integrable A μ)
    (right : Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p n - p 0) - A p| ∂μ) atTop (𝓝 0))
    (left : Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p 0 - p (-(n:ℤ))) - A p| ∂μ) atTop (𝓝 0))
    (i : ℤ) {κ : ℝ} (hκ : 0 < κ) : ∃ T₀ : ℝ, ∀ t : Time, T₀ ≤ t →
      t * ((∫ p, g (v + A p) ∂μ) - κ) ≤ gainMean P N W μ v i t := by
  classical
  have hμ := hl.1
  have lip := (speed_lip hg).1
  have hp (j : ℤ) := limit_coord h hg hl j
  -- a simple function close to A
  let η := min 1 (κ / 12)
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := min_le_left _ _
  have ηκ : 3 * η ≤ κ / 4 := by linarith [min_le_right 1 (κ / 12)]
  obtain ⟨s,near,ms⟩ := (memLp_one_iff_integrable.2 hA).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.2 η0).ne'
  have is : Integrable s μ := memLp_one_iff_integrable.1 ms
  have iAs : Integrable (fun p => |A p - s p|) μ := (hA.sub is).abs
  have near : ∫ p, |A p - s p| ∂μ ≤ η := by
    have e : ∫ p, |A p - s p| ∂μ = (eLpNorm (A - ⇑s) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hA.sub is).aestronglyMeasurable]
      exact integral_norm_eq_lintegral_eNorm (hA.sub is).aestronglyMeasurable
    rw [e]
    exact ENNReal.toReal_le_of_le_ofReal η0.le near.le
  set Q : Finset ℝ := s.range with hQ
  set K : ℝ := (Q.card : ℝ) with hK
  have K0 : 0 ≤ K := Nat.cast_nonneg _
  let ε := min (κ / 8) 1 / (K + 1)
  have ε0 : 0 < ε := by positivity
  have εK : K * ε ≤ min (κ / 8) 1 := by
    have : K * ε = min (κ / 8) 1 * (K / (K + 1)) := by simp only [ε]; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  have εκ : K * ε ≤ κ / 8 := εK.trans (min_le_left _ _)
  have ε1 : K * ε ≤ 1 := εK.trans (min_le_right _ _)
  obtain ⟨C,C0,err⟩ := line_error hp hA right left i ε0
  let e' := κ / (48 * (K + 1))
  have e0 : 0 < e' := by positivity
  have eκ : 12 * (K * e') ≤ κ / 4 := by
    have : 12 * (K * e') = κ / 4 * (K / (K + 1)) := by simp only [e']; field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  let G : ℝ → Time → S → ℝ := fun u t ω => straight (N ω) (W ω) u i 0 t
  let d : ℝ → Time → S → ℝ := fun u t ω => |G u t ω - t * g u|
  have d0 (u t ω) : 0 ≤ d u t ω := abs_nonneg _
  have id (u t) : Integrable (d u t) P :=
    ((ZeroTails.straight_int h u i t).sub (integrable_const _)).abs
  choose T₁ hT₁ sc using fun u => score_near h hg u i e0
  let B : ℝ → ℝ := fun a => T₁ (v+a) + T₁ (v+a+1) + T₁ (v+a-1)
  refine ⟨(∑ a ∈ Q, B a) + 1 + 4 * (K * C) / κ,fun t ht => ?_⟩
  have B0 (a : ℝ) : 0 ≤ B a := by
    have := hT₁ (v+a); have := hT₁ (v+a+1); have := hT₁ (v+a-1)
    simp only [B]; linarith
  have KC : 0 ≤ 4 * (K * C) / κ := by positivity
  have SB : 0 ≤ ∑ a ∈ Q, B a := Finset.sum_nonneg fun a _ => B0 a
  have t0 : (0 : ℝ) ≤ t := t.2
  have tC : K * C ≤ t * (κ / 4) := by
    have : 4 * (K * C) / κ ≤ t := by linarith
    rw [div_le_iff₀ hκ] at this; linarith
  let zz : ℝ → S → ℝ := fun a ω => d (v+a+1) t ω + d (v+a-1) t ω + 2 * d (v+a) t ω
  let Z : S → ℝ := fun ω => ∑ a ∈ Q, zz a ω
  have zz0 (a ω) : 0 ≤ zz a ω := by
    have := d0 (v+a+1) t ω; have := d0 (v+a-1) t ω; have := d0 (v+a) t ω
    simp only [zz]; linarith
  have Z0 (ω) : 0 ≤ Z ω := Finset.sum_nonneg fun a _ => zz0 a ω
  have izz (a) : Integrable (zz a) P := ((id _ _).add (id _ _)).add ((id _ _).const_mul 2)
  have iZ : Integrable Z P := integrable_finsetSum _ fun a _ => izz a
  have EZ : ∫ ω, Z ω ∂P ≤ 4 * (K * e') * t := by
    have one (a : ℝ) (ha : a ∈ Q) : ∫ ω, zz a ω ∂P ≤ 4 * e' * t := by
      have big : B a ≤ t := by
        have := Finset.single_le_sum (f := B) (fun a _ => B0 a) ha
        linarith
      have b₀ := hT₁ (v+a); have b₁ := hT₁ (v+a+1); have b₂ := hT₁ (v+a-1)
      simp only [B] at big
      have s₀ := sc (v+a) t (by linarith)
      have s₁ := sc (v+a+1) t (by linarith)
      have s₂ := sc (v+a-1) t (by linarith)
      have e : ∫ ω, zz a ω ∂P = (∫ ω, d (v+a+1) t ω ∂P) + (∫ ω, d (v+a-1) t ω ∂P) +
          2 * ∫ ω, d (v+a) t ω ∂P := by
        have two : Integrable (fun ω => d (v+a+1) t ω + d (v+a-1) t ω) P := (id _ _).add (id _ _)
        simp only [zz]
        rw [integral_add two ((id _ _).const_mul 2),
          integral_add (id _ _) (id _ _),integral_const_mul]
      rw [e]
      simp only [d, G]
      linarith
    calc _ = ∑ a ∈ Q, ∫ ω, zz a ω ∂P := integral_finsetSum _ fun a _ => izz a
      _ ≤ ∑ a ∈ Q, 4 * e' * t := Finset.sum_le_sum one
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have ig := speed_average hg hA v
  set I := ∫ p, g (v + A p) ∂μ with hI
  have ir := rise_integrable h hg hl t i
  -- the bound for fixed inputs
  have fixed : ∀ᵐ ω ∂P, t * I - 3 * t * η - K * (2 * ε * t + C) - (1 + η + K * ε) * Z ω ≤
      ∫ p, riseAt v t i (p,(N ω,W ω)) ∂μ := by
    filter_upwards [regular_clocks h,ir.prod_left_ae] with ω hω ip
    choose X hX low using fun a => follow hω v a t i
    let E : ℝ → Profile ℝ → ℝ := fun a p => |p (X a) - p i - A p * ((X a : ℝ) - i)|
    have iE (a) : Integrable (E a) μ :=
      (((hp (X a)).sub (hp i)).sub (hA.mul_const _)).abs
    have far (a : ℝ) (ha : a ∈ Q) : |(X a : ℝ) - i| ≤ 2 * t + Z ω := by
      have big : zz a ω ≤ Z ω := Finset.single_le_sum (fun a _ => zz0 a ω) ha
      refine (hX a).trans (le_trans ?_ (add_le_add_right big _))
      have side (r : ℝ) (hr : |r| ≤ 1) : |G (v+a+r) t ω - G (v+a) t ω| ≤
          d (v+a+r) t ω + d (v+a) t ω + t := by
        have e : G (v+a+r) t ω - G (v+a) t ω = (G (v+a+r) t ω - t * g (v+a+r)) -
          (G (v+a) t ω - t * g (v+a)) + t * (g (v+a+r) - g (v+a)) := by ring
        have l : |t * (g (v+a+r) - g (v+a))| ≤ t := by
          rw [abs_mul,abs_of_nonneg t0]
          refine mul_le_of_le_one_right t0 ((lip _ _).trans ?_)
          rwa [add_sub_cancel_left]
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) l)
      have h₁ := side 1 (by simp)
      have h₂ := side (-1) (by simp)
      rw [← sub_eq_add_neg] at h₂
      simp only [zz]
      change |G (v+a+1) t ω - G (v+a) t ω| + |G (v+a-1) t ω - G (v+a) t ω| ≤ _
      linarith
    have R0 : 0 ≤ 3 * t + Z ω := by linarith [Z0 ω]
    have point (p : Profile ℝ) : t * g (v + A p) - Z ω - (3 * t + Z ω) * |A p - s p| -
        ∑ a ∈ Q, E a p ≤ riseAt v t i (p,(N ω,W ω)) := by
      have ha : s p ∈ Q := s.mem_range_self p
      have l := low (s p) p
      have e₁ : E (s p) p ≤ ∑ a ∈ Q, E a p :=
        Finset.single_le_sum (f := fun a => E a p) (fun a _ => abs_nonneg _) ha
      have e₂ : t * g (v + s p) - Z ω ≤ G (v + s p) t ω := by
        have big : zz (s p) ω ≤ Z ω := Finset.single_le_sum (fun a _ => zz0 a ω) ha
        have := neg_abs_le (G (v + s p) t ω - t * g (v + s p))
        have h₁ := d0 (v + s p + 1) t ω
        have h₂ := d0 (v + s p - 1) t ω
        have h₃ := d0 (v + s p) t ω
        have h₄ : d (v + s p) t ω = |G (v + s p) t ω - t * g (v + s p)| := rfl
        simp only [zz] at big
        linarith
      have e₃ : t * g (v + A p) - t * |A p - s p| ≤ t * g (v + s p) := by
        have := (le_abs_self _).trans (lip (v + A p) (v + s p))
        rw [add_sub_add_left_eq_sub] at this
        have := mul_le_mul_of_nonneg_left this t0
        linarith
      have e₄ : -(|A p - s p| * (2 * t + Z ω)) ≤ (A p - s p) * ((X (s p) : ℝ) - i) := by
        refine le_trans (neg_le_neg ?_) (neg_abs_le _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (far _ ha) (abs_nonneg _)
      have e₅ := neg_abs_le (p (X (s p)) - p i - A p * ((X (s p) : ℝ) - i))
      change G (v + s p) t ω + (p (X (s p)) - p i) - s p * ((X (s p) : ℝ) - i) ≤ _ at l
      change |p (X (s p)) - p i - A p * ((X (s p) : ℝ) - i)| ≤ _ at e₁
      linarith
    have i₁ : Integrable (fun p => t * g (v + A p) - Z ω) μ :=
      (ig.const_mul _).sub (integrable_const _)
    have i₂ : Integrable (fun p => (3 * t + Z ω) * |A p - s p|) μ := iAs.const_mul _
    have i₃ : Integrable (fun p => ∑ a ∈ Q, E a p) μ := integrable_finsetSum _ fun a _ => iE a
    have i₁₂ : Integrable (fun p => t * g (v + A p) - Z ω - (3 * t + Z ω) * |A p - s p|) μ :=
      i₁.sub i₂
    have total := integral_mono (i₁₂.sub i₃) ip point
    have value : ∫ p, (t * g (v + A p) - Z ω - (3 * t + Z ω) * |A p - s p| - ∑ a ∈ Q, E a p) ∂μ =
        t * I - Z ω - (3 * t + Z ω) * (∫ p, |A p - s p| ∂μ) - ∑ a ∈ Q, ∫ p, E a p ∂μ := by
      rw [integral_sub i₁₂ i₃,integral_sub i₁ i₂,
        integral_sub (ig.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
        integral_finsetSum _ fun a _ => iE a]
      simp [hI]
    have sumE : ∑ a ∈ Q, ∫ p, E a p ∂μ ≤ K * (ε * (2 * t + Z ω) + C) := by
      calc _ ≤ ∑ a ∈ Q, (ε * (2 * t + Z ω) + C) := Finset.sum_le_sum fun a ha =>
            (err (X a)).trans (by gcongr; exact far a ha)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have small := mul_le_mul_of_nonneg_left near R0
    change ∫ p, (t * g (v + A p) - Z ω - (3 * t + Z ω) * |A p - s p| - ∑ a ∈ Q, E a p) ∂μ ≤ _
      at total
    rw [value] at total
    linarith
  have outer : t * I - 3 * t * η - K * (2 * ε * t + C) - (1 + η + K * ε) * ∫ ω, Z ω ∂P ≤
      gainMean P N W μ v i t := by
    rw [gainMean,integral_prod_symm _ ir]
    refine le_trans (le_of_eq ?_) (integral_mono_ae
      ((integrable_const _).sub (iZ.const_mul _)) ir.integral_prod_right fixed)
    change _ = ∫ ω, ((t * I - 3 * t * η - K * (2 * ε * t + C)) - (1 + η + K * ε) * Z ω) ∂P
    rw [integral_sub (integrable_const _) (iZ.const_mul _),integral_const_mul]
    simp
  have EZ0 : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg Z0
  have f₁ : (1 + η + K * ε) * ∫ ω, Z ω ∂P ≤ 3 * (4 * (K * e') * t) :=
    mul_le_mul (by linarith) EZ EZ0 (by norm_num)
  have f₂ := mul_le_mul_of_nonneg_right eκ t0
  have f₃ := mul_le_mul_of_nonneg_right ηκ t0
  have f₄ := mul_le_mul_of_nonneg_right εκ t0
  linarith

/-- **The gain from a profile with a slope.** -/
theorem averageGain : AverageGain.{u} := by
  intro S _ P _ N W h g hg v μ hl A hA _ right left
  have hμ := hl.1
  refine ⟨speed_average hg hA v,fun t ht i => ?_⟩
  rw [integral_congr_ae (rise_same h v t i)]
  change _ ≤ gainMean P N W μ v i t.toNNReal
  set r := t.toNNReal with hr
  have rt : (r : ℝ) = t := Real.coe_toNNReal t ht
  rw [← rt]
  set I := ∫ p, g (v + A p) ∂μ
  rcases eq_or_lt_of_le (zero_le : 0 ≤ r) with r0 | r0
  · have := gain_nat h hg hl i 0 0
    rw [← r0]
    simp only [Nat.cast_zero, zero_mul] at this
    simp [this]
  have r0' : (0 : ℝ) < r := r0
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨T₀,long⟩ := gain_long h hg hl hA right left i (show 0 < δ / r by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (T₀ / r) 0)
  have m0 : (0 : ℝ) < m := (le_max_right _ _).trans_lt hm
  have big := long (m * r) (by
    have := (le_max_left _ _).trans hm.le
    rw [div_le_iff₀ r0'] at this
    push_cast; exact this)
  rw [gain_nat h hg hl] at big
  push_cast at big
  have : (r : ℝ) * (I - δ / r) ≤ gainMean P N W μ v i r :=
    le_of_mul_le_mul_left (by rw [← mul_assoc]; exact big) m0
  have e : (r : ℝ) * (I - δ / r) = r * I - δ := by field_simp
  linarith

end TetrominoDeposition.Mix.ZeroRays
