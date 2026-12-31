/-
Le Chen. The common late scale for both readouts. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Settings
public import TetrominoDeposition.Ring.PoissonEstimates.Profiles
public import TetrominoDeposition.Ring.LateLower.Closure
public import TetrominoDeposition.Ring.LateUpper.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.PoissonEstimates

open Graphical Crossover

lemma late.{u} (d : Data) :
    ∃ (L₀ : ℕ) (k K : ℝ), 6 ≤ L₀ ∧ 0 < k ∧ 0 < K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), Valid d P N M →
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, d.t₀ ≤ T → (d.B T)^2 = (L:ℝ) →
          ∀ t : Time, T ≤ (t:ℝ) →
            let z := d.B T * Real.sqrt ((t:ℝ)/T)
            both P (flat L N M t) z z k K := by
  obtain ⟨m,c,hm,hc,hlo⟩ :=
    (lateLower.{u} d.α d.ha).2 d.B d.t₀ d.a d.b d.R d.F d.c d.hr
      d.hab d.hb d.hu d.hF d.hc d.C d.p d.hC d.hp d.δ d.t₁ d.q d.hδ d.hq
  obtain ⟨n,C,_,hC,hhi⟩ :=
    (lateUpper.{u} d.α d.ha).2 d.B d.t₀ d.a d.b d.R d.F d.c d.hr
      d.hab d.hb d.hu d.hF d.hc d.C d.p d.hC d.hp
  refine ⟨max m n, c^2, max C (C^2), hm.trans (le_max_left _ _), pow_pos hc _,
    hC.trans_le (le_max_left _ _), ?_⟩
  intro Ω _ P _ N M v L _ hL T hT he t ht z
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  have lo := hlo Ω P N M v.hm v.pen v.join v.short L hl T hT he 0 t bot_le
  have hi := hhi Ω P N M v.hm v.pen v.join L hl' T hT he 0 t bot_le
  simp only [NNReal.coe_zero, sub_zero] at lo hi
  obtain ⟨_,hx,hy,lx,ly⟩ := lo ht
  obtain ⟨hxc,ux⟩ := hi ht (some 0)
  obtain ⟨hyc,uy⟩ := hi ht none
  rw [mul_assoc] at lx ly ux uy
  have hz : 0 ≤ z := mul_nonneg (d.hr.2.2.2.1 T hT).le (Real.sqrt_nonneg _)
  apply from_slice v.hm
  exact ⟨moment_of_bounds hx hxc lx ux hc.le le_rfl (le_max_right _ _) (le_max_left _ _) hz,
    moment_of_bounds hy hyc ly uy hc.le le_rfl (le_max_right _ _) (le_max_left _ _) hz⟩

end TetrominoDeposition.Ring.PoissonEstimates
