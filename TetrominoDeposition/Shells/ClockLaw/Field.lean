/-
Le Chen. A stored field with unit jumps and no ties comes from marked clocks. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ClockLaw.Mix
public import TetrominoDeposition.Cell.ColourJumps

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Fresh

open Cell (AxisZ RecordZ Tag Horizon splice)
open Graphical (Counts regular ring)

/-- The conditions on one channel: each increase is by one, and the count is
constant just before and just after each time. -/
structure Channel (f : ℝ≥0 → ℤ) : Prop where
  zero : f 0 = 0
  mono : Monotone f
  right : ∀ t, ∀ᶠ s in 𝓝[>] t, f s = f t
  left : ∀ t, 0 < t → ∀ᶠ s in 𝓝[<] t, f t = f s ∨ f t = f s + 1

/-- Two channels with the same increases agree. -/
lemma Channel.ext {f g : ℝ≥0 → ℤ} (hf : Channel f) (hg : Channel g)
    (h : ∀ t, 0 < t → ((∀ s < t, f s < f t) ↔ ∀ s < t, g s < g t)) : f = g := by
  have hc : Continuous fun t => f t - g t := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt, nhds_discrete ℤ, tendsto_pure, ← nhdsLT_sup_nhdsGE, eventually_sup]
    constructor
    · rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
      · simp
      · have key {u : ℝ≥0 → ℤ} (hu : Channel u) : (¬ ∀ s < t, u s < u t) →
            ∀ᶠ s in 𝓝[<] t, u t = u s := by
          intro hn
          push Not at hn
          obtain ⟨c, hct, hc⟩ := hn
          filter_upwards [Ico_mem_nhdsLT hct] with s hs
          exact le_antisymm (hc.trans (hu.mono hs.1)) (hu.mono hs.2.le)
        by_cases hj : ∀ s < t, f s < f t
        · filter_upwards [hf.left t ht, hg.left t ht, self_mem_nhdsWithin] with s h1 h2 hs
          have h3 := hj s hs
          have h4 := (h t ht).mp hj s hs
          omega
        · filter_upwards [key hf hj, key hg (mt (h t ht).mpr hj)] with s h1 h2
          omega
    · rw [← insert_Ioi, nhdsWithin_insert, eventually_sup]
      refine ⟨by simp, ?_⟩
      filter_upwards [hf.right t, hg.right t] with s h1 h2
      omega
  funext t
  have h0 : f t - g t = f 0 - g 0 := hc.isConst_of_preconnectedSpace t 0
  have h1 := hf.zero
  have h2 := hg.zero
  omega

/-- Unit jumps in every channel, no two launches at a time and finitely many
launches at a site before each time. -/
structure Simple (z : RecordZ) : Prop where
  channel : ∀ p, Channel (z p)
  apart : ∀ p q t, Jump z p t → Jump z q t → p = q
  finite : ∀ p (T : ℝ≥0), {t | t ≤ T ∧ Jump z p t}.Finite

lemma Channel.leftLim {f : ℝ≥0 → ℕ} (hf : Channel fun t => (f t : ℤ)) {t : ℝ≥0} (ht : 0 < t) :
    (∀ s < t, f s < f t) ∧ f t = leftLim f t + 1 ∨
      (¬ ∀ s < t, f s < f t) ∧ f t = leftLim f t := by
  have hb : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hm : Monotone f := fun s u h => by exact_mod_cast hf.mono h
  have hl := hm.tendsto_leftLim t
  rw [nhds_discrete ℕ, tendsto_pure] at hl
  obtain ⟨s, ⟨h1, h2⟩, hs⟩ := ((hl.and (hf.left t ht)).and self_mem_nhdsWithin).exists
  have hs' : s < t := hs
  by_cases hj : ∀ s < t, f s < f t
  · have := hj s hs'
    exact .inl ⟨hj, by omega⟩
  · refine .inr ⟨hj, ?_⟩
    push Not at hj
    obtain ⟨c, hc, h⟩ := hj
    have h3 := hm.le_leftLim hc
    have h4 := hm.leftLim_le le_rfl (x := t)
    omega

lemma Channel.cadlag {f : ℝ≥0 → ℕ} (hf : Channel fun t => (f t : ℤ)) : IsCadlag f := by
  have hm : Monotone f := fun s u h => by exact_mod_cast hf.mono h
  constructor
  · intro t
    rw [ContinuousWithinAt, nhds_discrete ℕ, tendsto_pure]
    filter_upwards [hf.right t] with s hs
    exact_mod_cast hs
  · exact fun t => ⟨_, hm.tendsto_leftLim t⟩

end TetrominoDeposition.Shells.Fresh
