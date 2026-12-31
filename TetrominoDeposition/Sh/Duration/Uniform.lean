/-
Le Chen. The penalized shortfall event at every large duration with one probability
per radius. Book, Chapter 20 (E:sh-variance-10).
-/
module

public import TetrominoDeposition.Sh.Duration.Heights
public import TetrominoDeposition.Sh.Duration.GradientOsc
public import TetrominoDeposition.Sh.Duration.Shortfall

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter

namespace TetrominoDeposition.Sh.Duration

open Graphical Cell.FixedVariance
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v C c t₀ : ℝ} {b K : ℝ → ℝ}

lemma penalty_shortfall {l D t₁ : ℝ} (hN : Clocks P N)
    (hC : 0 < C) (hc : 0 < c) (htail : AnchorInverseTails P N v b C c t₀)
    (hK : ∀ q : ℝ, 1 ≤ q → 0 < K q) (hflat : AnchorFlatMoments.{u} K)
    (hl : 0 < l) (H : Heights.{u} b l D t₁)
    (hm : MeanBound.{u} v) (hb : Tendsto b atTop atTop) :
    ∃ δ η T : ℝ, 0 < δ ∧ 0 < η ∧ 1 ≤ T ∧ t₀ ≤ T ∧
      ∀ A : ℝ, 1 ≤ A → ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
        ∀ t : Time, T ≤ (t:ℝ) →
        p ≤ P.real {ω | endpointBound (N ω) t {y | |(y:ℝ)| ≤ A * b t ^ 2}
          (fun x y => (t:ℝ)*v - δ*b t - η*|(x:ℝ)-y| / b t)} := by
  obtain ⟨O,hO,hfour⟩ := flat_osc_four hK hflat
  have hw := zero_lt_one.trans_le (weight_one (2*C) c)
  obtain ⟨δ,η,B,hδ,hη,hB,hs⟩ :=
    shortfall.{u} hl (mul_pos (by norm_num : (0:ℝ) < 2) hw) hO hC hc
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hb.eventually (eventually_ge_atTop B))
  let T' := max (max 1 t₀) (max t₁ T)
  refine ⟨δ,η,T',hδ,hη,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro A hA
  obtain ⟨p,hp,hs'⟩ := hs A hA
  refine ⟨min p 1, lt_min hp zero_lt_one, min_le_right _ _,?_⟩
  intro t ht
  obtain ⟨htl,htr⟩ := max_le_iff.mp ht
  obtain ⟨htpos,ht₀⟩ := max_le_iff.mp htl
  obtain ⟨ht₁,ht'⟩ := max_le_iff.mp htr
  have hb' := hT _ ht'
  obtain ⟨hi,hm'⟩ := hm Ω P N hN t
  obtain ⟨hi₂,hu⟩ := site_second hN htail hC hc t ht₀
    (zero_lt_one.trans_le (hB.trans hb')) hi
  refine (min_le_left _ _).trans (hs' Ω P N hN v b t₀ htail t ht₀ hb' hi hm'
    (H Ω P N hN t ht₁).2.2.1 hi₂ hu ?_)
  exact hfour Ω P N hN t (by exact_mod_cast zero_lt_one.trans_le htpos)

end TetrominoDeposition.Sh.Duration
