/-
Le Chen. Unit 3 of T:power-velocity: one band on which the speed at every fraction in [0,1] is
differentiable, with a continuous and strictly increasing derivative. The upper and lower
bounds for the second differences have constants common to all positive fractions. Both are
closed under pointwise limits, so they hold at fraction zero, and they give the band. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Mix.PowerVelocity.Units
import TetrominoDeposition.Ages.SpeedInputDeriv
import TetrominoDeposition.Mix.LogClosure
import TetrominoDeposition.Mix.ModulusBend
import TetrominoDeposition.Mix.SingleJoin
import TetrominoDeposition.Mix.SingleVarianceProof
import TetrominoDeposition.Mix.ZeroShape
import TetrominoDeposition.Speed.LipschitzFromReach
import TetrominoDeposition.Speed.RandomSlopeZero

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace TetrominoDeposition.Mix.PowerVelocity

open Ages.SpeedInputProof

universe u

/-- A convex function with slopes at most one. Its second differences g(v+h) + g(v-h) - 2 g(v)
are at most h^(1+γ) near zero, and at least 2 δ(h). -/
structure BandShape (B γ r₀ H : ℝ) (δ : ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ univ g
  lipschitz : ∀ v w, |g v - g w| ≤ |v - w|
  upper : ∀ v, |v| ≤ B → ∀ h, 0 < h → h ≤ r₀ → g (v + h) + g (v - h) - 2 * g v ≤ h ^ γ * h
  lower : ∀ h, 0 < h → h ≤ H → ∀ v, |v| ≤ H - h → δ h ≤ (g (v + h) + g (v - h)) / 2 - g v

variable {B γ r₀ H : ℝ} {δ g : ℝ → ℝ}

/-- The shape passes to pointwise limits. -/
lemma BandShape.limit {k : ℕ → ℝ → ℝ} (hk : ∀ n, BandShape B γ r₀ H δ (k n))
    (lim : ∀ v, Tendsto (fun n => k n v) atTop (𝓝 (g v))) : BandShape B γ r₀ H δ g where
  convex := ⟨convex_univ, fun x _ y _ p q hp hq hpq =>
    le_of_tendsto_of_tendsto' (lim _) (((lim x).const_smul p).add ((lim y).const_smul q))
      fun n => (hk n).convex.2 (mem_univ x) (mem_univ y) hp hq hpq⟩
  lipschitz v w := le_of_tendsto' ((lim v).sub (lim w)).abs fun n => (hk n).lipschitz v w
  upper v hv h h0 h1 := le_of_tendsto' (((lim _).add (lim _)).sub ((lim v).const_mul 2))
    fun n => (hk n).upper v hv h h0 h1
  lower h h0 h1 v hv := ge_of_tendsto' ((((lim _).add (lim _)).div_const 2).sub (lim v))
    fun n => (hk n).lower h h0 h1 v hv

/-- The derivative increases by at least 2 δ(h)/h between two points at distance 2h. -/
lemma BandShape.deriv_lt (hg : BandShape B γ r₀ H δ g) (hδ : ∀ h, 0 < h → h ≤ H → 0 < δ h)
    {x y : ℝ} (hx : DifferentiableAt ℝ g x) (hy : DifferentiableAt ℝ g y) (hxy : x < y)
    (hh : (y - x) / 2 ≤ H) (hm : |(x + y) / 2| ≤ H - (y - x) / 2) : deriv g x < deriv g y := by
  set h := (y - x) / 2 with hd
  set m := (x + y) / 2 with hmd
  have h0 : 0 < h := by linarith
  have e1 : m + h = y := by linarith
  have e2 : m - h = x := by linarith
  have low := hg.lower h h0 hh m hm
  have pos := hδ h h0 hh
  rw [e1, e2] at low
  have a1 := hg.convex.deriv_le_slope (mem_univ x) (mem_univ m) (by linarith) hx
  have a2 := hg.convex.slope_le_deriv (mem_univ m) (mem_univ y) (by linarith) hy
  rw [slope_def_field, show m - x = h by linarith, le_div_iff₀ h0] at a1
  rw [slope_def_field, show y - m = h by linarith, div_le_iff₀ h0] at a2
  exact lt_of_mul_lt_mul_right (by linarith) h0.le

/-- The shape gives the band. -/
lemma BandShape.band (hg : BandShape B γ r₀ H δ g) (hδ : ∀ h, 0 < h → h ≤ H → 0 < δ h)
    (hγ : 0 < γ) (hr₀ : 0 < r₀) {R : ℝ} (hB : 4 * R ≤ B) (hH : 8 * R ≤ H) : StrictBand g R := by
  have hold := holder_of_bend hg.convex hg.lipschitz hγ hr₀ hg.upper
  have abs_band {v : ℝ} (hv : v ∈ Icc (-(4 * R)) (4 * R)) : |v| ≤ B := (abs_le.2 hv).trans hB
  refine ⟨fun v hv => (hold v (abs_band hv)).1, fun v hv => ?_, fun x hx y hy hxy => ?_⟩
  · rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have lim : Tendsto (fun w => (2 + 2 / r₀ ^ γ) * |w - v| ^ γ)
        (𝓝[Icc (-(4 * R)) (4 * R)] v) (𝓝 0) := by
      have c : Continuous fun w : ℝ => (2 + 2 / r₀ ^ γ) * |w - v| ^ γ :=
        continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
          fun _ => .inr hγ.le)
      have := (c.tendsto v).mono_left (nhdsWithin_le_nhds (s := Icc (-(4 * R)) (4 * R)))
      simpa [Real.zero_rpow hγ.ne'] using this
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hold w (abs_band hw)).2 v (abs_band hv)
  · refine hg.deriv_lt hδ (hold x (abs_band hx)).1 (hold y (abs_band hy)).1 hxy
      (by linarith [hx.1, hy.2]) (abs_le.2 ⟨?_, ?_⟩) <;> linarith [hx.1, hy.2]

/-- **Unit 3.** -/
theorem commonBand : CommonBand.{u} := by
  obtain ⟨B, γ, r₀, hB, hγ, hr₀, up⟩ := uniform_bend.{u} uniformSaving uniformLog
  obtain ⟨H, hH, low⟩ := uniformCurvature.{u}
  choose! δ hδ low using low
  have pos (S : Type u) [MeasurableSpace S] (X : Ages.Diagram S) :
      BandShape B γ r₀ H δ X.speed :=
    ⟨Speed.speed_convex X, Speed.speedLipschitz.{u} S X, up S X,
      fun h h0 h1 v hv => low h h0 h1 S X v hv⟩
  refine ⟨min B H / 8, by positivity, fun α g hg => ?_⟩
  have shape : BandShape B γ r₀ H δ g := by
    rcases (α.2.1 : (0 : ℝ) ≤ α).eq_or_lt with ha | ha
    · obtain rfl : α = 0 := Subtype.ext ha.symm
      obtain ⟨f, hf, k, hk, lim⟩ := ZeroShape.speed_limit.{u}
      obtain rfl := ZeroShape.speed_unique hf hg
      refine .limit (fun n => ?_) lim
      obtain ⟨S, _, X, hX⟩ := hk n
      exact hX ▸ pos S X
    · obtain ⟨S, _, X, hX⟩ := ZeroShape.speed_diagram ha hg
      exact hX ▸ pos S X
  have h1 := min_le_left B H
  have h2 := min_le_right B H
  exact shape.band hδ hγ hr₀ (by linarith) (by linarith)

end TetrominoDeposition.Mix.PowerVelocity
