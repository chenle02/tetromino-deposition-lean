/-
Le Chen. Replacing the clocks and the noise in the slab changes nothing
outside it. This joins `swapCounts` and `swapNoise` of F0a to `SameOutside` of `SlabStep`.
-/
module

public import TetrominoDeposition.Mix.LocalSwap
public import TetrominoDeposition.Mix.SlabStepProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good ring regular)

variable {n m n' : Counts} {w u : Noise} {a b t v : Time} {x₀ z : ℤ} {W : ℝ}

/-- The sites within W of x₀. -/
def slabSites (x₀ : ℤ) (W : ℝ) : Set ℤ := {z | |(z:ℝ) - x₀| ≤ W}

lemma clamp_below (hab : a ≤ b) (h : t ≤ a) : clampTime a b t = a := by
  rw [clampTime, max_eq_left h, min_eq_left hab]

lemma clamp_above (h : b ≤ t) : clampTime a b t = b := by
  rw [clampTime, min_eq_right (h.trans (le_max_right _ _))]

/-- Two counts that differ by a constant on some ages up to v ring together at v. -/
lemma ring_shift (hn : regular n) (hn' : regular n') {l : Time} (hl : l < v)
    (h : ∃ c k : ℕ, ∀ s, l < s → s ≤ v → n' z s + c = n z s + k) :
    ring n z v ↔ ring n' z v := by
  obtain ⟨c,k,h⟩ := h
  have ne : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨l,hl⟩
  have h1 := (hn z).2.1.tendsto_leftLim v
  have h2 := (hn' z).2.1.tendsto_leftLim v
  rw [nhds_discrete, tendsto_pure] at h1 h2
  obtain ⟨s,⟨e1,e2⟩,hs⟩ := ((h1.and h2).and (Ioo_mem_nhdsLT hl)).exists
  have g1 := h s hs.1 hs.2.le
  have g2 := h v hl le_rfl
  unfold ring
  rw [← e1, ← e2]
  exact and_congr_right fun _ => by omega

/-- **The replaced input is the old one outside the slab.** -/
theorem swap_outside (hab : a ≤ b) (hn : regular n)
    (hn' : regular (swapCounts (slabSites x₀ W) a b n m)) (w u : Noise) :
    SameOutside a b x₀ W n (swapCounts (slabSites x₀ W) a b n m) w
      (swapNoise (slabSites x₀ W) a b w u) := by
  constructor
  · intro z v hv
    rcases eq_zero_or_pos v with rfl | h0
    · exact ⟨fun h => absurd h.1 (lt_irrefl _),fun h => absurd h.1 (lt_irrefl _)⟩
    by_cases hz : z ∈ slabSites x₀ W
    · rcases hv with hv | hv | hv
      · exact absurd hz (not_le.2 hv)
      · refine ring_shift hn hn' h0 ⟨0,0,fun s _ hs => ?_⟩
        simp [swapCounts, hz, clamp_below hab (hs.trans hv)]
      · refine ring_shift hn hn' hv ⟨n z b - n z a,m z b - m z a,fun s hs _ => ?_⟩
        have h1 := (hn z).2.1 hs.le
        simp only [swapCounts, hz, ite_true, clamp_above hs.le]
        omega
    · exact ring_shift hn hn' h0 ⟨0,0,fun s _ _ => by simp [swapCounts, hz]⟩
  · intro z s t hst hv
    by_cases hz : z ∈ slabSites x₀ W
    · rcases hv with hv | hv | hv
      · exact absurd hz (not_le.2 hv)
      · simp only [swapNoise, hz, ite_true, clamp_below hab hv, clamp_below hab (hst.trans hv)]
        ring
      · simp only [swapNoise, hz, ite_true, clamp_above hv, clamp_above (hv.trans hst)]
        ring
    · simp [swapNoise, hz]

/-- With an independent copy in the slab, almost surely both inputs are good, have càdlàg noise and
agree outside the slab. That the replaced input is again a sticky noise is `boxSwap` of F0a. -/
theorem swap_good.{v} {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N M : Ω → Counts} {V U : Ω → Noise} (h : StickyNoise P N V)
    (h' : StickyNoise P M U) (hi : IndepFun (fun ω => (N ω, V ω)) (fun ω => (M ω, U ω)) P)
    (hab : a ≤ b) (x₀ : ℤ) (W : ℝ) : ∀ᵐ ω ∂P,
      let n' := swapCounts (slabSites x₀ W) a b (N ω) (M ω)
      let w' := swapNoise (slabSites x₀ W) a b (V ω) (U ω)
      good (N ω) ∧ good n' ∧ (∀ i, IsCadlag (V ω i)) ∧ (∀ i, IsCadlag (w' i)) ∧
        SameOutside a b x₀ W (N ω) n' (V ω) w' := by
  have k := (boxSwap Ω P N M V U hi (slabSites x₀ W) a b hab).1 h h'
  filter_upwards [Cell.search_event h.clocks, Cell.search_event k.clocks, h.cadlag, k.cadlag]
    with ω g₁ g₂ c₁ c₂
  exact ⟨g₁.1,g₂.1,c₁,c₂,swap_outside hab g₁.1.1 g₂.1.1 _ _⟩

end TetrominoDeposition.Mix
