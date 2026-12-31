/-
Specialize the uniform clock estimates to the chain envelope of L:graphical.
Every actual predecessor gives one of the 4 × 6 envelope choices.
We adapt the ordered path count in M. D. Penrose, Growth and roughness of the interface for
ballistic deposition (2008).
-/
module

public import TetrominoDeposition.Graphical.Series
public import TetrominoDeposition.Graphical.Rules

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Graphical

variable {n : Counts} {b : Marks} {x a j c : ℤ} {s t u : Time}
  {g : Mark} {w w' : Set Time} {k : ℕ}

lemma chain_series (n : Counts) (s : Time) (k : ℕ) (x : ℤ) (w : Set Time) :
    chain n s k x w ↔
    series n s (Finset.Icc (0 : ℤ) 3) (Finset.Icc (-1 : ℤ) 4) k x w := by
  induction k generalizing x w with
  | zero => exact Iff.rfl
  | succ k ih => simp only [chain, series, ih]

theorem depth_and_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (h : Clocks P N) :
    DepthBound P N ∧ ∀ᵐ ω ∂P, good (N ω) := by
  let J := Finset.Icc (0 : ℤ) 3
  let C := Finset.Icc (-1 : ℤ) 4
  constructor
  · intro s t hst x k _
    have hm := series_bound h hst J C k x
    have hc : (J.card : ℝ) * C.card = 24 := by
      rw [show J.card = 4 by decide, show C.card = 6 by decide]
      norm_num
    simp only [chain_series]
    rw [hc] at hm
    exact hm
  · filter_upwards [regular_ae h, bounded_series_all h J C] with ω hr hb
    refine ⟨hr, fun s t hst x => ?_⟩
    simpa only [chain_series] using hb s t hst x

lemma child_distance (hj : x-a ∈ footprint g) (hc : c ∈ readers g) :
    |a+c-x| ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (footprint_range _ _ hj)
  obtain ⟨h₃,h₄⟩ := Finset.mem_Icc.mp (readers_range hc)
  rw [abs_le]
  omega

theorem step_bounds : StepBounds := by
  intro g j hj
  obtain ⟨_, hr, hb, hw⟩ := marked_offsets g j hj
  refine ⟨hr, by unfold weight; omega, fun c hc => ⟨?_, hw c hc⟩⟩
  simpa using child_distance (a := 0) (x := j) (by simpa using hj) hc

lemma chain_mono (hc : chain n s k x w) (hw : w ⊆ w') : chain n s k x w' := by
  rw [chain_series] at hc ⊢
  exact series_mono hc hw

lemma Last.shorter (l : Last n b x w u a g) (hd : ¬chain n s (k+1) x w)
    (hc : c ∈ readers g) : ¬chain n s k (a+c) (Ioo s u) := by
  intro h
  apply hd
  refine ⟨u, l.mem, x-a, footprint_range _ _ l.hit, ?_, c, readers_range hc, ?_⟩
  · simpa using l.fire.1
  · simpa using h

lemma depth_window (hn : good n) (x : ℤ) (s : Time) (hw : ∀ v ∈ w, s < v ∧ v ≤ t) :
    ∃ k, ¬chain n s (k+1) x w := by
  obtain ⟨k, hk⟩ := hn.2 s (max s t) (le_max_left _ _) x
  exact ⟨k, fun hc => hk (chain_mono hc fun v hv =>
    ⟨(hw v hv).1, (hw v hv).2.trans (le_max_right _ _)⟩)⟩

end TetrominoDeposition.Graphical
