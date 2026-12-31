/-
Le Chen. Column and spatial mean before the matching time. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Settings
public import TetrominoDeposition.Ring.PoissonEstimates.Profiles
public import TetrominoDeposition.Ring.EarlyLower.Closure
public import TetrominoDeposition.Ring.EarlyUpper.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.PoissonEstimates

open Graphical Crossover

lemma early.{u} (d : Data) :
    ∃ S k K : ℝ, d.t₀ ≤ S ∧ 0 < k ∧ 0 < K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), Valid d P N M →
        ∀ (L : ℕ) [NeZero L], 6 ≤ L → ∀ t : Time, S ≤ (t:ℝ) → (d.B t)^2 ≤ (L:ℝ) →
          both P (flat L N M t) (d.B t) ((d.B t)^2 / Real.sqrt L) k K := by
  obtain ⟨S,c,C,hS,hc,hC,hlo⟩ :=
    (earlyLower.{u} d.α d.ha).2 d.B d.t₀ d.a d.R d.F d.c d.hr
      d.hF d.hc d.C d.p d.hC d.hp d.δ d.t₁ d.q d.hδ d.hq
  obtain ⟨S',D,_,_,hhi⟩ :=
    (earlyUpper.{u} d.α d.ha).2 d.B d.t₀ d.a d.R d.F d.c d.hr
      d.hF d.hc d.C d.p d.hC d.hp
  let K := max (max C D) (max (C^2) (D^2))
  have h : max C D ≤ K := le_max_left _ _
  have h' : max (C^2) (D^2) ≤ K := le_max_right _ _
  have hCK := (le_max_left C D).trans h
  refine ⟨max S S', c^2, K, hS.trans (le_max_left _ _), pow_pos hc _, hC.trans_le hCK, ?_⟩
  intro Ω _ P _ N M v L _ hL t ht hw
  obtain ⟨hs,hs'⟩ := max_le_iff.mp ht
  have hb := d.hr.2.2.2.1 _ (hS.trans hs)
  have lo := hlo Ω P N M v.hm v.pen v.one v.short L hL 0 t bot_le
  have hi := hhi Ω P N M v.hm v.pen v.one L (by omega) 0 t bot_le
  simp only [NNReal.coe_zero, sub_zero] at lo hi
  obtain ⟨_,hx,hy,hxc,_,lx,_,ux,ly,_⟩ := lo hs hw
  obtain ⟨hyc,uy⟩ := hi hs' hw
  apply from_slice v.hm
  constructor
  · exact moment_of_bounds (hx.mono_exponent (by norm_num)) hxc lx ux hc.le le_rfl
      ((le_max_left _ _).trans h') hCK hb.le
  · rw [mul_div_assoc] at ly uy
    exact moment_of_bounds (hy.mono_exponent (by norm_num)) hyc ly uy hc.le le_rfl
      ((le_max_right _ _).trans h') ((le_max_right _ _).trans h) (by positivity)

end TetrominoDeposition.Ring.PoissonEstimates
