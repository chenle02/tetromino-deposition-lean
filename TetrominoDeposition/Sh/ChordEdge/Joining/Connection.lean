/-
Le Chen. P:sh-chord B2. A connection within the residual time at a bounded linear cost. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Terminal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Filter
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

open Link.MarkReplace

lemma inside {y : ℤ} (hd : 0 < d) (hd' : d < 1) (hr : 0 < r)
    (hy : |(y:ℝ) - (1-d/2)*r| ≤ d/16*r) {n : Counts} {b : Marks} (hn : good n)
    (hR : (1-d/16)*r ≤ (chordRight n b t 0:ℝ))
    (hL : (1-d/16)*r ≤ (chordLeft n b t 0:ℝ)) : y ∈ chordReach n b t 0 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rw [(chordReachLaw.{0}.1 _ hn b 0).1 t,mem_Icc,zero_sub,zero_add]
  constructor
  · exact_mod_cast (show -(chordLeft n b t 0:ℝ) ≤ y by nlinarith)
  · exact_mod_cast (show (y:ℝ) ≤ chordRight n b t 0 by linarith only [h₂,hR,mul_pos hd hr])

theorem connect (hμ : 0 < chordClock μ) (hc : Inputs μ ρ frames labels)
    (hd : 0 < d) (hd' : d < 1) (hη : 0 < η) :
    ∃ H u : ℝ, 0 < H ∧ 1 ≤ u ∧ ∀ r : ℝ, u ≤ r → ∀ y : ℤ,
      |(y:ℝ) - (1-d/2)*r| ≤ d/16*r →
      let t := chordTime μ r
      ρ {f | ¬ probe (initialWindow t) y 0 (-⌊H*r⌋) (tape (early t f))} ≤
        ENNReal.ofReal (η/4) := by
  let ε := η/8
  have hε : 0 < ε := by unfold ε; positivity
  let δ := d/16
  have hδ : 0 < δ := by unfold δ; positivity
  let H := (96*Real.exp 1 / chordClock μ) / ε
  have hH : 0 < H := by unfold H; positivity
  have he : 96*Real.exp 1 / chordClock μ ≤ H*ε := le_of_eq (div_mul_cancel₀ _ hε.ne').symm
  obtain ⟨u,hu⟩ := eventually_atTop.1 (reach_small (d:=16*δ*ε) (by positivity))
  refine ⟨H,max 1 u,hH,le_max_left _ _,?_⟩
  intro r hr y hy
  have h1 := (le_max_left _ _).trans hr
  have hr0 := zero_lt_one.trans_le h1
  have hs : 4*Real.sqrt r ≤ δ*r*ε := by
    exact (hu r ((le_max_right _ _).trans hr)).trans_eq (by ring)
  have hdep := depth hμ hc hr0 hH he
  have hreach := reach_event hμ hc h1 hδ hs
  have hw := hdep.both hreach (c:=1-η/4) (by unfold ε; linarith)
  let t := chordTime μ r
  have hp : AtLeast ρ (1-η/4) fun f =>
      probe (initialWindow t) y 0 (-⌊H*r⌋) (tape (early t f)) := by
    refine hw.weaken le_rfl ?_
    rintro f ⟨⟨hn,hdp,hb⟩,hR,hL⟩
    rw [probe_early_iff (f:=f) ⟨hn,hdp⟩]
    exact last_reward hn hdp (inside hd hd' hr0 hy hn hR hL) hb
  dsimp only
  rw [← ofReal_measureReal (measure_ne_top ρ _)]
  exact ENNReal.ofReal_le_ofReal (hp.failure.trans (by linarith))

end TetrominoDeposition.Sh.ChordEdge.Joining
