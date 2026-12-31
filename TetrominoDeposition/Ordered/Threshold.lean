module

public import TetrominoDeposition.Ordered.Radii
public import TetrominoDeposition.Ordered.Absorb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n r a β γ K B : ℝ} {b : ℕ}

/-- One threshold for all data in the family, after choosing a smaller
positive loss exponent and requesting the total mass estimate at γ/2. -/
lemma estimate_scale (hr : 0 < r) (hu : r < 1/2) (ha : 0 < a) (hg : 0 < γ)
    (b : ℕ) (hk : 0 < K) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ η c M S D R : ℝ, Estimates n a (γ/2) K B η c M S D R →
      ScaleBounds n (slope r / 2) (2 * slope r) (lossPower a) γ (dyadicCount n r)
        b η c M S D R := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop 1),
    hlim.eventually (large_count hr hu b), hlim.eventually (envelopes ha hg hk B)]
    with n hn hc he
  obtain ⟨hb,hl,hh⟩ := hc
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he
  intro η c M S D R h
  exact ⟨hn, hb, hl, hh, h.shell.trans h₁, h.volume.trans h₂, h.envelope.trans h₃,
    h.total.trans h₄, h.discarded.trans h₅, h.restored.trans h₅⟩

end TetrominoDeposition.Ordered
