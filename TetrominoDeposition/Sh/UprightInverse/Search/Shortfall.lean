/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/Shortfall.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.ShortCover

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical
open Cell.Shortfall (near indices)

/-- The deficit, penalty coefficient and scale threshold precede A.
Only the number of small windows, hence the probability, depends on A. -/
lemma shortfall.{u} {c₀ C₀ K C c : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hK : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ δ η B₀ : ℝ, 0 < δ ∧ 0 < η ∧ 1 ≤ B₀ ∧
      ∀ A : ℝ, 1 ≤ A → ∃ p : ℝ, 0 < p ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N → ∀ (v : ℝ) (b : ℝ → ℝ) (t₀ : ℝ),
          TailBounds P N v b C c t₀ → ∀ t : Time, t₀ ≤ (t:ℝ) → B₀ ≤ b t →
          Integrable (field N t 0 0) P → (∫ ω, field N t 0 0 ω ∂P) ≤ (t:ℝ)*v →
          c₀ * b t ≤ (∫ ω, |field N t 0 0 ω - ∫ r, field N t 0 0 r ∂P| ∂P) →
          Integrable (fun ω => (field N t 0 0 ω - (t:ℝ)*v)^2) P →
          (∫ ω, (field N t 0 0 ω - (t:ℝ)*v)^2 ∂P) ≤ C₀ * b t ^ 2 →
          ShortOscillation P N t K →
          p ≤ P.real {ω | endpointBound (N ω) t {y | |(y:ℝ)| ≤ A * b t ^ 2}
            (fun x y => (t:ℝ)*v - δ*b t - η*|(x:ℝ)-y| / b t)} := by
  let ρ := (c₀ / (4*(8*C₀/c₀))) / 2
  let δ := c₀ / 16
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨d,hd,hd',hsmall⟩ := short_radius hρ hδ hK
  obtain ⟨u,θ,hu,hcost,hθ,hθ',he⟩ := short_threshold hρ hδ hC hc
  refine ⟨δ/2,θ/2,max 1 (2/d),half_pos hδ,half_pos hθ,le_max_left _ _,?_⟩
  intro A hA
  refine ⟨ρ ^ (indices d A).card,pow_pos hρ _,?_⟩
  intro Ω _ P _ N hN v b t₀ htails t ht hB hi hm hl hj hs ho
  obtain ⟨hb,hb'⟩ := max_le_iff.mp hB
  have hpos := zero_lt_one.trans_le hb
  obtain ⟨hn,hn',hlen⟩ := Cell.Shortfall.size hd hb hb'
  have hdiam := hn'.trans (mul_le_of_le_one_left (sq_nonneg _) hd')
  have hsite := Cell.Shortfall.site hpos hc₀ hC₀ hi hm hl hj hs
  apply short_cover hN t _ hd hA hn hlen hρ
  intro z
  have hz : ρ + ρ ≤ P.real {ω | field N t 0 z ω < (t:ℝ)*v - 2*δ*b t} := by
    rw [short_site_eq hN t z]
    simpa only [ρ,δ,add_halves] using hsite
  obtain ⟨ho₁,ho₂⟩ := ho _ hn z
  have hosc := Cell.Shortfall.fluctuation hpos hδ hK hsmall hn' ho₁ ho₂
  have hpen := (htails t ht u hu).1 _ (short_diameter hdiam z)
  exact short_block hN hθ hθ' he hz hosc (hpen.trans hcost)

end TetrominoDeposition.Sh.Upright.Inverse.Search
