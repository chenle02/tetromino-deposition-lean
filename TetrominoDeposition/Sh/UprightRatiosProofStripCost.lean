/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Strict annealed loss in
the narrow strip, before selecting the age. Adapted from Cell.PhysicalConfinement modules
Drift and PhysicalConfinementTarget.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofDrift
public import TetrominoDeposition.Sh.UprightRatiosProofModulus

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Endgame Function Cell.PhysicalConfinement Gaussian
open scoped ENNReal

theorem strip_cost.{u} {v B : ℝ → ℝ} (data : Data.{u} v B) :
    ∃ K ζ θ δ C T : ℝ, 1 ≤ K ∧ 0 < ζ ∧ ζ < 1 / 8 ∧ 0 < θ ∧ 0 < δ ∧ δ < 1 ∧
      0 < C ∧ 1 ≤ T ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ∀ (w t : Time), T ≤ (t : ℝ) →
          let b := B (t : ℝ)
          let k : ℤ := ⌈9 * ζ * b ^ 2⌉
          ∃ Y : ℝ → Ω → ℝ, ∀ z : ℝ,
            Measurable (Y z) ∧
            (∀ᵐ ω ∂P, IsGreatest
              (physicalStripValues (N ω) Upright.M w t z (v 0) b ζ K) (Y z ω)) ∧
            IndepFun (Y z) (Y (z + k)) P ∧ IdentDistrib (Y z) (Y (z + k)) P P ∧
            (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y z ω)) ∂P) ≤ ENNReal.ofReal (1 - δ) ∧
            ∃ H : Ω → ℝ, Measurable H ∧
              (∀ᵐ ω ∂P, ∀ x y q : ℤ, q ∈ weightsAt (N ω) Upright.M w (w + t) x y →
                |(y : ℝ) - z| ≤ b ^ 2 → ((q : ℝ) - (t : ℝ) * v 0) / b ≤ H ω) ∧
              (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * H ω)) ∂P) ≤ ENNReal.ofReal C := by
  have hB := data.scale
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hstrong,_⟩ := Modulus.estimates data
  obtain ⟨C,t₀,hC,ht₀,hobj⟩ := hstrong 1 2 zero_lt_one (by norm_num)
  obtain ⟨c,L,t₁,hpos,hflat⟩ := data.stats
  obtain ⟨R,hR⟩ := data.spatial
  obtain ⟨F,hF,hOsc⟩ := spatialOscillation.{u}.1 R 1 le_rfl
  obtain ⟨K,ζ,hk,hζ,hζ',hsmall⟩ := strip_parameters hpos hF L
  have hK := zero_lt_one.trans_le hk
  obtain ⟨θ,hθ,hθ',hθK,hr,hδ⟩ := strip_theta hpos hC hk
  obtain ⟨t₃,hwide⟩ := wide_strip hB.2.2.2.1 hζ
  let T := max (max t₀ t₁) t₃
  refine ⟨K,ζ,θ,θ*c/8,1+C,T,hk,hζ,hζ',hθ,by positivity,hδ,by positivity,
    le_max_of_le_left (le_max_of_le_left ht₀),?_⟩
  intro Ω _ P _ N hm w t ht b k
  obtain ⟨⟨h₀,h₁⟩,h₃⟩ := (show (t₀ ≤ (t:ℝ) ∧ t₁ ≤ (t:ℝ)) ∧ t₃ ≤ (t:ℝ) by
    simpa only [T,max_le_iff] using ht)
  have ht' := ht₀.trans h₀
  have htpos := zero_lt_one.trans_le ht'
  have hb : 0 < b := hB.1 t htpos
  have hw : 1 < ζ*b^2 := hwide t h₃
  have hstat := hflat Ω P N hm t h₁
  have ho := hOsc Ω P (Excess.gridFlat N t) (hR Ω P N hm t ht')
  obtain ⟨Y,hY⟩ := stripCopies stripReader Ω P N hm w t (v 0) b ζ K htpos hb hζ hw
  refine ⟨Y,fun z => ?_⟩
  obtain ⟨hy,hg,hi,he⟩ := hY z
  obtain ⟨hyi,hym⟩ := strip_mean_bound hm hb hK hw hpos hF hsmall hstat ho
    hy hg (hY (z+k)).2.1 hi he
  obtain ⟨H,hmH,hdom,hbudget⟩ := hobj Ω P N hm z w t h₀
  have hpair := strip_exp_pair hθ hθ' hθK hK hC hr hy hyi hym hmH
    ((hdom.and hg).mono fun _ h => strip_under_free hζ' h.1 h.2) hbudget
  exact ⟨hy,hg,hi,he,hpair.1,H,hmH,hdom.mono (fun _ h => free_objective h),hpair.2⟩

end Strip

end TetrominoDeposition.Sh.Upright.Ratios
