/-
Le Chen. `ZeroStationary` from `AverageGain`. The gain from below and the loss of gradient
give E g(v+A) + |E A| <= g(v). The speed is convex and 1-Lipschitz, so at a slope interior to
no affine interval A = 0. Then the profile has mean zero, the mean gain is t g(v), and the
supremum over a window is of smaller order than the window. For the last one the window is
moved to [0,2m] by a shift, and split into blocks. Book, Chapter 14, proof of
L:power-invariant.
-/
module

public import TetrominoDeposition.Mix.ZeroGainLowTarget
public import TetrominoDeposition.Mix.ZeroStationaryTarget
public import TetrominoDeposition.Speed.RandomMeanBound
import TetrominoDeposition.Mix.ZeroLoss
import TetrominoDeposition.Mix.ZeroShape
import TetrominoDeposition.Mix.ZeroLimit
import TetrominoDeposition.Speed.RandomSlopeZero

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell Speed Ages ZeroScore

universe u

section Convex

variable {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} [IsProbabilityMeasure κ]

/-- A convex 1-Lipschitz function g, interior to no affine interval at v, and a random slope A
with E g(v+A) + |E A| <= g(v). Then A = 0. -/
lemma slope_vanish {g : ℝ → ℝ} (gc : ConvexOn ℝ univ g) (lip : ∀ x y, |g x - g y| ≤ |x - y|)
    {v : ℝ} (na : NotInteriorAffine g v) {A : Z → ℝ} (hA : Integrable A κ)
    (hI : Integrable (fun z => g (v + A z)) κ)
    (le : ∫ z, g (v + A z) ∂κ + |∫ z, A z ∂κ| ≤ g v) : A =ᵐ[κ] 0 := by
  let G : ℝ → ℝ := fun x => g (v + x)
  have G0 : G 0 = g v := by simp only [G, add_zero]
  have Gc : ConvexOn ℝ univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := gc.2 (mem_univ (v + x)) (mem_univ (v + y)) ha hb hab
    simp only [smul_eq_mul, G] at h ⊢
    rw [show v + (a * x + b * y) = a * (v + x) + b * (v + y) by linear_combination (-v) * hab]
    exact h
  have Gl (x y : ℝ) : |G x - G y| ≤ |x - y| := by
    have := lip (v + x) (v + y)
    rwa [show v + x - (v + y) = x - y by ring] at this
  have Gcont : Continuous G := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using Gl x y
  have up (x : ℝ) : G x ≤ G 0 + |x| := by
    have := (le_abs_self _).trans (Gl x 0)
    rw [sub_zero] at this
    linarith
  have piece {b' b c : ℝ} (hb' : b' < 0) (hb : 0 < b)
      (h : ∀ x ∈ Icc b' b, G x = G 0 + c * x) : False := by
    refine na ⟨v + b', v + b, c, g v - c * v, by linarith, by linarith, fun y hy => ?_⟩
    have := h (y - v) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp only [G, add_sub_cancel, add_zero] at this
    rw [this]
    ring
  obtain ⟨c,sub⟩ := convex_support Gc
  have c1 (x : ℝ) : c * x ≤ |x| := by linarith [sub x, up x]
  set a := ∫ z, A z ∂κ
  let φ : Z → ℝ := fun z => G (A z) - (G 0 + c * A z)
  have iL : Integrable (fun z => G 0 + c * A z) κ := (integrable_const _).add (hA.const_mul c)
  have iφ : Integrable φ κ := hI.sub iL
  have φ0 : 0 ≤ φ := fun z => sub_nonneg.2 (sub (A z))
  have mφ : ∫ z, φ z ∂κ = ∫ z, g (v + A z) ∂κ - (g v + c * a) := by
    simp only [φ]
    rw [integral_sub hI iL,integral_add (integrable_const _) (hA.const_mul c),
      integral_const_mul,integral_const,probReal_univ,one_smul,G0]
  have ca : -|a| ≤ c * a := by
    have := c1 (-a)
    rw [abs_neg] at this
    linarith
  have z0 : ∫ z, φ z ∂κ = 0 := le_antisymm (by rw [mφ]; linarith) (integral_nonneg φ0)
  have ca' : c * a = -|a| := le_antisymm (by rw [mφ] at z0; linarith) ca
  have jensen : G a ≤ ∫ z, G (A z) ∂κ := Gc.map_integral_le Gcont.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hA hI
  have a0 : a = 0 := by
    by_contra hne
    have e₁ : G a = G 0 + c * a := le_antisymm (by
      have : ∫ z, G (A z) ∂κ = ∫ z, g (v + A z) ∂κ := rfl
      rw [this] at jensen
      linarith) (sub a)
    have e₂ : G (-a) = G 0 + c * (-a) := le_antisymm (by
      have := up (-a)
      rw [abs_neg] at this
      linarith) (sub (-a))
    rcases lt_or_gt_of_ne hne with neg | pos
    · exact piece neg (by linarith) (affine_between Gc neg (by linarith) sub e₁ e₂)
    · exact piece (by linarith : -a < 0) pos (affine_between Gc (by linarith) pos sub e₂ e₁)
  have φe : φ =ᵐ[κ] 0 := (integral_eq_zero_iff_of_nonneg φ0 iφ).1 z0
  -- if A is not zero it takes both signs on the zero set of φ
  have one_side {B : Z → ℝ} (hB : Integrable B κ) (B0 : ∫ z, B z ∂κ = 0) (ne : ¬ B =ᵐ[κ] 0) :
      ∃ z, 0 < B z ∧ φ z = 0 := by
    by_contra no
    push Not at no
    have neg : 0 ≤ᵐ[κ] fun z => -B z := φe.mono fun z hz => by
      have : ¬ 0 < B z := fun h => no z h hz
      simp only [Pi.zero_apply]
      linarith
    have := (integral_eq_zero_iff_of_nonneg_ae neg hB.neg).1 (by
      rw [integral_neg,B0,neg_zero])
    exact ne (this.mono fun z hz => neg_eq_zero.1 hz)
  by_contra ne
  obtain ⟨z₁,p₁,q₁⟩ := one_side hA a0 ne
  obtain ⟨z₂,p₂,q₂⟩ := one_side hA.neg (by
    simp only [Pi.neg_apply]
    rw [integral_neg]
    exact neg_eq_zero.2 a0) fun h => ne (h.mono fun z hz => neg_eq_zero.1 hz)
  have p₂' : A z₂ < 0 := neg_pos.1 p₂
  exact piece p₂' p₁ (affine_between Gc p₂' p₁ sub (sub_eq_zero.1 q₂) (sub_eq_zero.1 q₁))

omit [IsProbabilityMeasure κ] in
lemma tail_tendsto {φ : Z → ℝ} (hφ : Integrable φ κ) :
    Tendsto (fun c : ℕ => ∫ z, max 0 (φ z - c) ∂κ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := κ)
    (F := fun (c : ℕ) z => max 0 (φ z - c)) (f := fun _ => (0 : ℝ)) (fun z => |φ z|)
    (fun c => aestronglyMeasurable_const.sup
      (hφ.aestronglyMeasurable.sub aestronglyMeasurable_const)) hφ.abs
    (fun c => Eventually.of_forall fun z => by
      have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (by linarith [le_abs_self (φ z)]))
    (Eventually.of_forall fun z => tendsto_nhds_of_eventually_eq (by
      filter_upwards [eventually_ge_atTop ⌈φ z⌉₊] with c hc
      exact max_eq_left (sub_nonpos.2 (Nat.ceil_le.1 hc))))
  rw [integral_zero] at this
  exact this

end Convex

section Window

variable {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ]

lemma posMax_continuous (n : ℕ) : Continuous (posMax 0 n) :=
  Continuous.finset_sup'_apply _ fun j _ =>
    ((continuous_apply ((j : ℕ) : ℤ)).sub continuous_const).abs

lemma posMax_nonneg (n : ℕ) (p : Profile ℝ) : 0 ≤ posMax 0 n p :=
  (abs_nonneg _).trans (Finset.le_sup' (fun j : ℕ => |p j - 0 * j|)
    (Finset.mem_range.2 (Nat.succ_pos n)))

lemma le_posMax {n j : ℕ} (hj : j ≤ n) (p : Profile ℝ) : |p j| ≤ posMax 0 n p := by
  calc |p j| = |p j - 0 * j| := by rw [zero_mul,sub_zero]
    _ ≤ _ := Finset.le_sup' (fun j : ℕ => |p j - 0 * j|)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

omit [IsProbabilityMeasure μ] in
lemma posMax_int (co : ∀ i : ℤ, Integrable (fun p : Profile ℝ => p i) μ) (n : ℕ) :
    Integrable (posMax 0 n) μ := by
  refine Integrable.mono' (integrable_finsetSum (Finset.range (n+1)) fun j _ =>
    (co ((j : ℕ) : ℤ)).abs) (posMax_continuous n).measurable.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (posMax_nonneg n p)]
  refine Finset.sup'_le _ _ fun j hj => ?_
  rw [zero_mul,sub_zero]
  exact Finset.single_le_sum (f := fun j : ℕ => |p j|) (fun _ _ => abs_nonneg _) hj

/-- The mean of the maximum over [0,n], by blocks of length k. -/
lemma posMax_mean (h0 : ∀ᵐ p ∂μ, p 0 = 0)
    (sh : ∀ i : ℤ, MeasurePreserving (fun p => repin (Graphical.shift i p)) μ μ)
    (co : ∀ i : ℤ, Integrable (fun p : Profile ℝ => p i) μ) {k : ℕ} (hk : 0 < k) (n : ℕ) (c : ℕ) :
    ∫ p, posMax 0 n p ∂μ ≤ ((n / k + 1 : ℕ) : ℝ) * (∫ p, |p k| ∂μ) + c +
      ((n / k + 1 : ℕ) : ℝ) * ∫ p, max 0 (blockVar 0 k 0 p - c) ∂μ := by
  have ig (i : ℤ) : Integrable (fun p : Profile ℝ => |grad p i|) μ := ((co (i+1)).sub (co i)).abs
  have iV : Integrable (blockVar 0 k 0) μ :=
    (integrable_finsetSum _ fun i _ => ig _).add (integrable_const _)
  let U : Profile ℝ → ℝ := fun p => max 0 (blockVar 0 k 0 p - c)
  have iU : Integrable U μ := by
    refine (iV.sub (integrable_const (c : ℝ))).pos_part.congr (Eventually.of_forall fun p => ?_)
    exact max_comm _ _
  let R (b : ℕ) (p : Profile ℝ) : Profile ℝ := repin (Graphical.shift ((b * k : ℕ) : ℤ) p)
  have inc (b : ℕ) (p : Profile ℝ) : blockInc 0 k b p = R b p k := by
    simp only [blockInc, R, repin, Graphical.shift, zero_mul, sub_zero]
    push_cast
    ring_nf
  have var (b : ℕ) (p : Profile ℝ) : blockVar 0 k b p = blockVar 0 k 0 (R b p) := by
    simp only [blockVar, grad, R, repin, Graphical.shift, sub_sub_sub_cancel_right]
    push_cast
    ring_nf
  have i₁ (b : ℕ) : Integrable (fun p => |blockInc 0 k b p|) μ := by
    simp only [inc]
    exact ((sh _).integrable_comp (co k).abs.aestronglyMeasurable).2 (co k).abs
  have m₁ (b : ℕ) : ∫ p, |blockInc 0 k b p| ∂μ = ∫ p, |p k| ∂μ := by
    simp only [inc]
    exact integral_comp_preserving (sh _) (F := fun p => |p k|) (co k).abs.aestronglyMeasurable
  have cut (b : ℕ) : (fun p => max 0 (blockVar 0 k b p - c)) = fun p => U (R b p) :=
    funext fun p => by rw [var b p]
  have i₂ (b : ℕ) : Integrable (fun p => max 0 (blockVar 0 k b p - c)) μ := by
    rw [cut b]
    exact ((sh _).integrable_comp iU.aestronglyMeasurable).2 iU
  have m₂ (b : ℕ) : ∫ p, max 0 (blockVar 0 k b p - c) ∂μ = ∫ p, U p ∂μ := by
    rw [cut b]
    exact integral_comp_preserving (sh _) (F := U) iU.aestronglyMeasurable
  have s₁ := integrable_finsetSum (Finset.range (n/k+1)) fun b _ => i₁ b
  have s₂ := integrable_finsetSum (Finset.range (n/k+1)) fun b _ => i₂ b
  have s₃ : Integrable (fun p => (∑ b ∈ Finset.range (n/k+1), |blockInc 0 k b p|) + (c : ℝ)) μ :=
    s₁.add (integrable_const _)
  calc _ ≤ ∫ p, ((∑ b ∈ Finset.range (n/k+1), |blockInc 0 k b p|) + c +
          ∑ b ∈ Finset.range (n/k+1), max 0 (blockVar 0 k b p - c)) ∂μ :=
        integral_mono_ae (posMax_int co n) (s₃.add s₂)
          (h0.mono fun p hp => posMax_le 0 hk n c.cast_nonneg p hp)
    _ = _ := by
        rw [integral_add s₃ s₂,integral_add s₁ (integrable_const _),
          integral_finsetSum _ fun b _ => i₁ b,integral_finsetSum _ fun b _ => i₂ b,
          integral_const,probReal_univ,one_smul]
        simp only [m₁, m₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The supremum over the window [-m,m] is at most twice the maximum over [0,2m] seen from -m. -/
lemma window_shift (m : ℕ) {p : Profile ℝ} (h0 : p 0 = 0) :
    (⨆ j : Finset.Icc (-(m:ℤ)) m, |p j|) ≤
      2 * posMax 0 (2*m) (repin (Graphical.shift (-(m:ℤ)) p)) := by
  have : Nonempty (Finset.Icc (-(m:ℤ)) m) := ⟨⟨0,by simp⟩⟩
  refine ciSup_le fun ⟨j,hj⟩ => ?_
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.1 hj
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + m by omega)
  have a := le_posMax (show k ≤ 2*m by omega) (repin (Graphical.shift (-(m:ℤ)) p))
  have b := le_posMax (show m ≤ 2*m by omega) (repin (Graphical.shift (-(m:ℤ)) p))
  have e : p j = repin (Graphical.shift (-(m:ℤ)) p) k - repin (Graphical.shift (-(m:ℤ)) p) m := by
    have e₁ : (k:ℤ) + -(m:ℤ) = j := by omega
    simp only [repin, Graphical.shift, e₁, add_neg_cancel, h0]
    ring
  change |p j| ≤ _
  rw [e]
  linarith [abs_sub (repin (Graphical.shift (-(m:ℤ)) p) k)
    (repin (Graphical.shift (-(m:ℤ)) p) m)]

/-- A stationary profile with average zero satisfies E:power-spatial-mean. -/
theorem spatial_mean (h0 : ∀ᵐ p ∂μ, p 0 = 0)
    (sh : ∀ i : ℤ, MeasurePreserving (fun p => repin (Graphical.shift i p)) μ μ)
    (co : ∀ i : ℤ, Integrable (fun p : Profile ℝ => p i) μ)
    (av : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∫ p, |p n| ∂μ) atTop (𝓝 0)) : SpatialMean μ := by
  let Q (m : ℕ) : Profile ℝ → ℝ := fun p =>
    2 * posMax 0 (2*m) (repin (Graphical.shift (-(m:ℤ)) p))
  have iQ (m : ℕ) : Integrable (Q m) μ := (((sh _).integrable_comp
    (posMax_int co (2*m)).aestronglyMeasurable).2 (posMax_int co (2*m))).const_mul 2
  have mQ (m : ℕ) : ∫ p, Q m p ∂μ = 2 * ∫ p, posMax 0 (2*m) p ∂μ := by
    simp only [Q]
    rw [integral_const_mul,integral_comp_preserving (sh _)
      (posMax_int co (2*m)).aestronglyMeasurable]
  have n0 (m : ℕ) (p : Profile ℝ) : 0 ≤ ⨆ j : Finset.Icc (-(m:ℤ)) m, |p j| :=
    Real.iSup_nonneg fun _ => abs_nonneg _
  have int (m : ℕ) : Integrable (fun p : Profile ℝ => ⨆ j : Finset.Icc (-(m:ℤ)) m, |p j|) μ := by
    refine Integrable.mono' (iQ m) (Measurable.iSup fun j : Finset.Icc (-(m:ℤ)) m =>
      (continuous_abs.comp (continuous_apply (j : ℤ))).measurable).aestronglyMeasurable ?_
    filter_upwards [h0] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (n0 m p)]
    exact window_shift m hp
  refine ⟨int,tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun m => ha.trans_le
    (div_nonneg (integral_nonneg (n0 m)) m.cast_nonneg),fun ε hε => ?_⟩⟩
  -- first the block, then the level inside a block
  obtain ⟨k,hk,k0⟩ := ((av.eventually (gt_mem_nhds (show 0 < ε/16 by positivity))).and
    (eventually_gt_atTop 0)).exists
  have kr : (0:ℝ) < k := Nat.cast_pos.2 k0
  rw [inv_mul_lt_iff₀ kr] at hk
  have iV : Integrable (blockVar 0 k 0) μ :=
    (integrable_finsetSum _ fun i _ => ((co _).sub (co _)).abs).add (integrable_const _)
  obtain ⟨c,hc⟩ := ((tail_tendsto iV).eventually
    (gt_mem_nhds (show 0 < k * (ε/16) by positivity))).exists
  let C : ℝ := k * (ε/8) + c
  have C0 : 0 ≤ C := by positivity
  filter_upwards [eventually_gt_atTop ⌈4 * C / ε⌉₊] with m hm
  have hm' : 4 * C / ε < m := (Nat.le_ceil _).trans_lt (Nat.cast_lt.2 hm)
  have mr : (0:ℝ) < m := (div_nonneg (by positivity) hε.le).trans_lt hm'
  rw [div_lt_iff₀ hε] at hm'
  have b := posMax_mean h0 sh co k0 (2*m) c
  set q : ℝ := ((2*m/k + 1 : ℕ) : ℝ)
  have q0 : 0 < q := Nat.cast_pos.2 (Nat.succ_pos _)
  have hq : q * k ≤ 2 * m + k := by
    have : ((2*m/k : ℕ) : ℝ) * k ≤ 2 * m := by exact_mod_cast Nat.div_mul_le_self (2*m) k
    have e : q = ((2*m/k : ℕ) : ℝ) + 1 := by simp only [q]; push_cast; ring
    rw [e]
    linarith
  have b₁ := mul_le_mul_of_nonneg_left hk.le q0.le
  have b₂ := mul_le_mul_of_nonneg_left hc.le q0.le
  have b₃ := mul_le_mul_of_nonneg_right hq (show 0 ≤ ε/8 by positivity)
  have total : ∫ p, posMax 0 (2*m) p ∂μ ≤ m * (ε/4) + C := by
    simp only [C]
    linarith
  rw [div_lt_iff₀ mr]
  calc _ ≤ ∫ p, Q m p ∂μ := integral_mono_ae (int m) (iQ m) (h0.mono fun p hp => window_shift m hp)
    _ ≤ 2 * (m * (ε/4) + C) := by rw [mQ]; linarith
    _ < ε * m := by linarith

end Window

section Limit

variable {S : Type u} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise} {v : ℝ} {μ : Measure (Profile ℝ)} {g : ℝ → ℝ}

/-- The mean of every coordinate is a multiple of the mean gradient. -/
lemma limit_zero (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    (e : ∫ p, grad p 0 ∂μ = 0) (i : ℤ) : ∫ p : Profile ℝ, p i ∂μ = 0 := by
  have co := limit_coord h hg hl
  have G (j : ℤ) : ∫ p, grad p j ∂μ = 0 := by
    rw [← e,← integral_comp_preserving (limit_preserving h hl j)
      (F := fun p : Profile ℝ => grad p 0) (limit_gradient h hg hl 0).1.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [grad, repin, Graphical.shift]
    ring_nf
  induction i using Int.induction_on with
  | zero => rw [integral_congr_ae (hl.2.1.mono fun p h => h),integral_zero]
  | succ i ih =>
    have := G i
    simp only [grad] at this
    rw [integral_sub (co _) (co _),ih,sub_zero] at this
    exact this
  | pred i ih =>
    have := G (-(i:ℤ) - 1)
    simp only [grad, sub_add_cancel] at this
    rw [integral_sub (co _) (co _),ih,zero_sub,neg_eq_zero] at this
    exact this

/-- **The random slope is zero.** -/
theorem limit_slope (low : AverageGain.{u}) (h : BrownianClocks P N W) (hs : ScoreSpeed.{u} 0 g)
    (hl : SlopeLimit P N W v μ) (na : NotInteriorAffine g v) {A : Profile ℝ → ℝ}
    (hA : Integrable A μ) (mean : ∫ p, A p ∂μ = ∫ p, grad p 0 ∂μ)
    (inv : (A ∘ shiftMap) =ᵐ[μ] A)
    (fwd : Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p n - p 0) - A p| ∂μ) atTop (𝓝 0))
    (bwd : Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p 0 - p (-(n:ℤ))) - A p| ∂μ) atTop (𝓝 0)) :
    A =ᵐ[μ] 0 := by
  have hμ := hl.1
  have hg := speed_zero hs
  obtain ⟨hI,gain⟩ := low S P N W h g hg v μ hl A hA inv fwd bwd
  refine slope_vanish (ZeroShape.speed_shape hs).1 (speed_lip hg).1 na hA hI ?_
  set I := ∫ p, g (v + A p) ∂μ
  set a := |∫ p, A p ∂μ|
  have a0 : 0 ≤ a := abs_nonneg _
  have one (n : ℕ) : I + a / (1 + 1 / ((n:ℝ) + 1)) ≤ g v := by
    let t : ℝ := 1 / ((n:ℝ) + 1)
    have t0 : 0 < t := by positivity
    have x := gain t t0.le 0
    have y := limit_gain_loss h hg hl t0.le
    rw [← mean] at y
    have ex : t / (1 + t) ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 / (1 + t) := by
        rw [Real.exp_neg,← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp t])
      have e : t / (1 + t) = 1 - 1 / (1 + t) := by field_simp; ring
      rw [e]
      linarith
    have z := mul_le_mul_of_nonneg_right ex a0
    have e : t * (I + a / (1 + t)) = t * I + t / (1 + t) * a := by ring
    refine le_of_mul_le_mul_left ?_ t0
    change t * (I + a / (1 + t)) ≤ t * g v
    rw [e]
    linarith
  have lim : Tendsto (fun n : ℕ => I + a / (1 + 1 / ((n:ℝ) + 1))) atTop
      (𝓝 (I + a / (1 + 0))) := tendsto_const_nhds.add (tendsto_const_nhds.div
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat) (by norm_num))
  have := le_of_tendsto' lim one
  rwa [add_zero,div_one] at this

/-- The third clause of `ZeroStationary`. -/
theorem limit_stationary (low : AverageGain.{u}) (h : BrownianClocks P N W)
    (hs : ScoreSpeed.{u} 0 g) (hl : SlopeLimit P N W v μ) (na : NotInteriorAffine g v) :
    SlopeInvariant g P N W v μ ∧ SpatialMean μ := by
  have hμ := hl.1
  have hg := speed_zero hs
  have co := limit_coord h hg hl
  obtain ⟨A,hA,mean,inv,fwd,bwd⟩ := limit_average h hg hl
  have A0 := limit_slope low h hs hl na hA mean inv fwd bwd
  have e : ∫ p, grad p 0 ∂μ = 0 := by
    rw [← mean,integral_congr_ae A0]
    exact integral_zero _ _
  have gain := (low S P N W h g hg v μ hl A hA inv fwd bwd).2
  have eI : ∫ p, g (v + A p) ∂μ = g v := by
    rw [integral_congr_ae (g := fun _ => g v) (A0.mono fun p hp => by
      simp only [hp, Pi.zero_apply, add_zero]),integral_const,probReal_univ,one_smul]
  rw [eI] at gain
  refine ⟨⟨fun i => ⟨co i,limit_zero h hg hl e i,limit_shift h hl i⟩,fun t ht =>
    ⟨limit_invariant h hl t,fun i => ?_⟩⟩,spatial_mean hl.2.1 (limit_preserving h hl) co ?_⟩
  · obtain ⟨int,le⟩ := limit_gain h hg hl ht i
    exact ⟨int,le.antisymm (gain t ht i)⟩
  · refine fwd.congr fun n => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [A0,hl.2.1] with p hp h0
    rw [hp,h0,Pi.zero_apply,sub_zero,sub_zero,abs_mul,abs_of_nonneg (by positivity)]

end Limit

/-- **`ZeroStationary` from `AverageGain`.** -/
theorem stationary_of_gain (low : AverageGain.{u}) : ZeroStationary.{u} :=
  fun _ hs _ _ _ _ _ _ h => ⟨fun v t _ i => zero_gradient h (speed_zero hs) v t i,
    fun v => ⟨zero_limit h (speed_zero hs) v,fun na _ hl => limit_stationary low h hs hl na⟩⟩

end TetrominoDeposition.Mix.ZeroRays
