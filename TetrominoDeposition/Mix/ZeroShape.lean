/-
Le Chen. The shape of the speed at the Brownian endpoint α = 0, without hypotheses: it exists,
is unique, convex and even, and is at least |v|. It is the limit of the speeds of the diagrams
at α > 0, by the joint continuity of unit E3. Used by the stationary laws at α = 0 and by the
last step of `BrownianStrict`.
-/
module

public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Ages.ScoreInput
import TetrominoDeposition.Mix.Frac.Speed
import TetrominoDeposition.Mix.NoiseExists
import TetrominoDeposition.Mix.SpeedBridge
import TetrominoDeposition.Graphical.Depth
import TetrominoDeposition.Cell.Bits
import TetrominoDeposition.Speed.StrictClauses

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace TetrominoDeposition.Mix.ZeroShape

open Ages (Diagram)

universe u

/-! ### Uniqueness -/

/-- The heights of the Brownian model exist on every realization of its inputs. -/
theorem heights_exist {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → ℤ → ℝ≥0 → ℕ} {W : S → ℤ → ℝ≥0 → ℝ} (h : BrownianClocks P N W) (v : ℝ) :
    ∃ H, BrownianHeights P N W v H := by
  obtain ⟨U, mU, use⟩ := noiseConstruction 0
  refine ⟨fun ω => U (N ω, W ω, fun i => v * i), fun i t => ?_, ?_⟩
  · exact (mU i t).comp (h.1.1.prodMk (h.2.1.prodMk measurable_const))
  · filter_upwards [(Graphical.depth_and_good (N := N) (P := P) h.1).2,
      (Frac.brownian_mix h).cadlag] with ω hω hw
    have p := (use _ hω (W ω) hw fun i => v * i).1
    simp only [NoisePath, add_zero] at p
    exact p

/-- The speed at α = 0 is unique. -/
theorem speed_unique {g k : ℝ → ℝ} (hg : ScoreSpeed.{u} 0 g) (hk : ScoreSpeed.{u} 0 k) :
    g = k := by
  obtain ⟨S, _, P, _, N, W, h⟩ := Frac.brownian_exists.{u}
  funext v
  obtain ⟨H, hH⟩ := heights_exist h v
  have hs : IsScore 0 v P fun ω s => H ω 0 s := .inr ⟨rfl, N, W, H, h, hH, fun _ _ => rfl⟩
  exact tendsto_nhds_unique (hg v S P _ hs).2 (hk v S P _ hs).2

/-! ### The limit of the speeds at positive fractions -/

/-- At a positive fraction the speed of `SpeedContinuous` is the speed of a diagram. -/
lemma speed_diagram {α : unitInterval} (ha : 0 < (α : ℝ)) {g : ℝ → ℝ} (hg : ScoreSpeed.{u} α g) :
    ∃ (S : Type u) (_ : MeasurableSpace S) (X : Diagram S), X.speed = g := by
  obtain ⟨S, i, P, hP, N, B, hm⟩ := Cell.bits_exist.{u} α
  exact ⟨S, i, ⟨α, ha, P, hP, N, B, hm⟩, SpeedBridge.score_speed_at hg _ rfl⟩

/-- Fractions 1/(n+1), which tend to zero. -/
def small (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by positivity,
    (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩

lemma small_pos (n : ℕ) : 0 < ((small n : unitInterval) : ℝ) := by
  change 0 < 1 / ((n : ℝ) + 1)
  positivity

lemma small_tendsto : Tendsto small atTop (𝓝 0) :=
  tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat

/-- The speed at α = 0 is the limit of the speeds of diagrams. -/
theorem speed_limit : ∃ g : ℝ → ℝ, ScoreSpeed.{u} 0 g ∧ ∃ k : ℕ → ℝ → ℝ,
    (∀ n, ∃ (S : Type u) (_ : MeasurableSpace S) (X : Diagram S), X.speed = k n) ∧
    ∀ v, Tendsto (fun n => k n v) atTop (𝓝 (g v)) := by
  obtain ⟨g, hg, hc⟩ := Frac.speedContinuous.{u}
  exact ⟨g 0, hg 0, fun n => g (small n), fun n => speed_diagram (small_pos n) (hg _),
    fun v => (hc.tendsto (0, v)).comp (small_tendsto.prodMk_nhds tendsto_const_nhds)⟩

/-- **The shape of the speed at α = 0.** The last clause carries a chord bound common to all
diagrams to α = 0. -/
theorem speed_shape {g : ℝ → ℝ} (h : ScoreSpeed.{u} 0 g) : ConvexOn ℝ univ g ∧
    (∀ x, g (-x) = g x) ∧ (∀ x, |x| ≤ g x) ∧
    ∀ c : ℝ, (∀ (S : Type u) [MeasurableSpace S] (X : Diagram S), X.speed 1 - X.speed 0 ≤ c) →
      g 1 - g 0 ≤ c := by
  obtain ⟨f, hf, k, hk, lim⟩ := speed_limit.{u}
  obtain rfl := speed_unique hf h
  have shape (n : ℕ) : ConvexOn ℝ univ (k n) ∧ (∀ x, k n (-x) = k n x) ∧ ∀ x, |x| ≤ k n x := by
    obtain ⟨S, _, X, hX⟩ := hk n
    rw [← hX]
    exact ⟨Speed.speed_convex X, Speed.speed_even X, Speed.abs_le_speed X⟩
  refine ⟨⟨convex_univ, fun x _ y _ p q hp hq hpq =>
    le_of_tendsto_of_tendsto' (lim _) (((lim x).const_smul p).add ((lim y).const_smul q))
      fun n => (shape n).1.2 (mem_univ x) (mem_univ y) hp hq hpq⟩, fun x => ?_, fun x => ?_,
    fun c hc => ?_⟩
  · exact tendsto_nhds_unique (lim (-x)) ((lim x).congr fun n => ((shape n).2.1 x).symm)
  · exact ge_of_tendsto' (lim x) fun n => (shape n).2.2 x
  · refine le_of_tendsto' ((lim 1).sub (lim 0)) fun n => ?_
    obtain ⟨S, _, X, hX⟩ := hk n
    rw [← hX]
    exact hc S X

end TetrominoDeposition.Mix.ZeroShape
