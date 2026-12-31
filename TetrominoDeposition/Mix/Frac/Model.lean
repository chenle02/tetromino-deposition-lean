/-
Le Chen. Proof of `FractionLimits`, step 7: at every fraction in [0,1] the scores of the statement
are the largest rewards of one model, with rate-one clocks, the reward √α and the noise of step 2.
-/
module

public import TetrominoDeposition.Mix.Frac.Words
public import TetrominoDeposition.Mix.Frac.Noise
public import TetrominoDeposition.Mix.FractionLimitTarget
import TetrominoDeposition.Mix.Bridge
import TetrominoDeposition.Mix.SpeedBridge
import TetrominoDeposition.Graphical.Depth
import TetrominoDeposition.Graphical.Uniqueness
import TetrominoDeposition.Cell.RealRow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Frac

open Graphical Cell
open Ages (Diagram)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A trajectory from a line is read by the largest reward. -/
theorem path_value {n : Counts} {w : Noise} {r v : ℝ} {h : ℤ → Time → ℝ} (hn : good n)
    (hw : ∀ i, IsCadlag (w i)) (p : NoisePath r n w (fun x => v * (x : ℝ)) h) (y : ℤ)
    (s : Time) : h y s - v * y = value r n w v y s := by
  obtain ⟨U,-,hU⟩ := noiseConstruction r
  obtain ⟨-,uniq,great⟩ := hU n hn w hw fun x => v * (x : ℝ)
  have e := uniq h p
  have g := (great 0 s bot_le y).2
  rw [← e] at g
  refine (IsGreatest.csSup_eq (s := (fun p : List ℤ × ℤ × ℝ => p.2.2 + v * ((p.2.1 : ℝ) - y)) ''
    noiseRoutes r n w 0 s y) ⟨?_,?_⟩).symm
  · obtain ⟨q,hq,hv⟩ := g.1
    refine ⟨q,hq,?_⟩
    dsimp only at hv ⊢
    rw [(p q.2.1).1] at hv
    linarith
  · rintro _ ⟨q,hq,rfl⟩
    have := g.2 ⟨q,hq,rfl⟩
    dsimp only at this ⊢
    rw [(p q.2.1).1] at this
    linarith

/-- The Brownian heights of the statement. -/
lemma brownian_value [IsProbabilityMeasure P] {N : Ω → Counts} {W : Ω → ℤ → Time → ℝ}
    (h : BrownianClocks P N W) {v : ℝ} {H : Ω → ℤ → Time → ℝ} (hH : BrownianHeights P N W v H) :
    ∀ᵐ ω ∂P, ∀ y s, H ω y s - v * y = value 0 (N ω) (W ω) v y s := by
  filter_upwards [hH.2, (depth_and_good (N := N) (P := P) h.1).2, (brownian_mix h).cadlag]
    with ω hp hn hw y s
  refine path_value hn hw (fun i => ?_) y s
  obtain ⟨h1,h2,h3,h4⟩ := hp i
  exact ⟨h1,h2,h3,fun t ht hr => by rw [h4 t ht hr, add_zero]⟩

/-- The physical heights of the statement, through the sticky bridge. -/
lemma sticky_value (X : Diagram Ω) {v : ℝ} {H : Ω → ℤ → Time → ℝ}
    (hH : LineHeights X.law X.N X.B (v / √(X.α : ℝ)) H) :
    ∀ᵐ ω ∂X.law, ∀ (y : ℤ) (s : Time),
      √(X.α : ℝ) * H ω y (s / unitInterval.toNNReal X.α) - v * y -
        √(X.α : ℝ) * (1 - X.α) * s / X.α = value √(X.α : ℝ) (eClocks X ω) (sNoise X ω) v y s := by
  filter_upwards [hH.2, (depth_and_good (N := X.N) (P := X.law) X.clocks.1).2,
    (depth_and_good (N := eClocks X) (P := X.law) (Bridge.noise_law X).clocks).2,
    (Bridge.noise_law X).cadlag, (Bridge.stickyBridge Ω X).2] with ω hp hn hn' hw hb y s
  have hd : √(X.α : ℝ) ≠ 0 := (Real.sqrt_pos.mpr X.pos).ne'
  have e := flow_unique reads_real hn ((SpeedBridge.line_solution hn.1 _ _).mp hp)
  have ht : s / unitInterval.toNNReal X.α = X.physical s := by
    apply NNReal.eq
    rw [Diagram.physical, Real.coe_toNNReal _ (div_nonneg s.coe_nonneg X.pos.le), NNReal.coe_div]
    rfl
  have hs : (fun i : ℤ => v * (i : ℝ) / X.d) = fun i : ℤ => v / √(X.α : ℝ) * i :=
    funext fun i => by rw [Diagram.d]; ring
  have k := path_value hn' hw (hb.1 fun x => v * (x : ℝ)) y s
  rw [Diagram.d] at k
  rw [← k, ht, Diagram.evolve, hs, ← e, Diagram.drift, Diagram.d]
  ring

/-- **One model for all fractions.** -/
theorem field_model [IsProbabilityMeasure P] {α : unitInterval} {G : Ω → ℝ → ℤ → ℝ≥0 → ℝ}
    (h : IsScoreField α P G) : ∃ N W, MixNoise α P N W ∧
      ∀ v, ∀ᵐ ω ∂P, ∀ y s, G ω v y s = value √(α : ℝ) (N ω) (W ω) v y s := by
  rcases h with ⟨h0,N,B,H,hm,hH,e⟩ | ⟨h0,N,W,H,hm,hH,e⟩
  · let X : Diagram Ω := ⟨α,h0,P,inferInstance,N,B,hm⟩
    refine ⟨eClocks X,sNoise X,sticky_mix X,fun v => ?_⟩
    filter_upwards [sticky_value X (hH v)] with ω hω y s
    rw [e]
    exact hω y s
  · refine ⟨N,W,by rw [h0]; exact brownian_mix hm,fun v => ?_⟩
    filter_upwards [brownian_value hm (hH v)] with ω hω y s
    rw [e, h0, Real.sqrt_zero]
    exact hω y s

end TetrominoDeposition.Mix.Frac
