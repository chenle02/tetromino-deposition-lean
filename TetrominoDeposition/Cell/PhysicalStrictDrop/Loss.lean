/-
Le Chen. Uniform exponential loss on one slab at the selected age. Book, Chapter 16
(E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.LossBudget
public import TetrominoDeposition.Cell.PhysicalStrictDrop.LossExp
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

/-- Add the four bounds at one deterministic slab and centre. The upper
displacement test uses the same exceptional set as the strip test. -/
lemma slab_loss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {G : Reader} {w t : Time}
    {v b ζ p l θ δ z K C C₂ C₄ L e ε a : ℝ}
    (hm : MarkedClocks α P N M) (hg : Reads G t v b ζ p l)
    (hb : 0 < b) (hζ : 0 < ζ) (hz : ζ < 1/8) (hl : 0 < l) (hp : l < p)
    (hθ : 0 < θ) (_hδ : 0 < δ) (hd : δ < 1) (he : 0 < e)
    (hc : 0 < C) (hc₂ : 0 < C₂) (hc₄ : 0 < C₄) (ha : 0 < a)
    (h₁ : Real.exp (-(θ * (p-l) * (ζ/4))) * C ≤ δ/8)
    (h₂ : Real.exp (-(θ * L / 2)) * C₂ ≤ δ/8)
    (h₃ : Real.exp (θ * (p+l) * e) * (1-δ) ≤ 1-δ + δ/8)
    (h₄ : a * C₄ + (1/a) * ε ≤ δ/8)
    {E : Set Ω} (hE : MeasurableSet E) (hP : P.real E ≤ ε)
    (hconf : ∀ ω ∉ E, ∀ (x y q : ℤ) (cs : List ℤ),
        Route (N ω) (marks (M ω)) w y (Ioc w (w+t)) cs x q →
        |(y:ℝ) - z| ≤ ζ * b^2 →
        -L ≤ ((q:ℝ) - (t:ℝ)*v)/b →
        1-ζ/4 ≤ ((x:ℝ)-y)/b^2 →
        inPhysicalStrip (N ω) (marks (M ω)) w t z b ζ cs x y q ∧
          ((x:ℝ)-y)/b^2 ≤ 1+e)
    {Y H H₂ H₄ : Ω → ℝ} (mY : Measurable Y)
    (aY : ∀ᵐ ω ∂P, IsGreatest (physicalStripValues (N ω) (marks (M ω)) w t z v b ζ K) (Y ω))
    (bY : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y ω)) ∂P) ≤ ENNReal.ofReal (1-δ))
    (mH : Measurable H)
    (aH : ∀ᵐ ω ∂P, ∀ x y q : ℤ, q ∈ weightsAt (N ω) (marks (M ω)) w (w+t) x y →
      |(y:ℝ) - z| ≤ b^2 → ((q:ℝ)-(t:ℝ)*v)/b ≤ H ω)
    (bH : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * H ω)) ∂P) ≤ ENNReal.ofReal C)
    (m₂ : Measurable H₂)
    (a₂ : ∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) (marks (M ω)) w t v b (2*(p+l)) z → u ≤ H₂ ω)
    (b₂ : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ/2 * H₂ ω)) ∂P) ≤ ENNReal.ofReal C₂)
    (m₄ : Measurable H₄)
    (a₄ : ∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) (marks (M ω)) w t v b (p+l) z → u ≤ H₄ ω)
    (b₄ : (∫⁻ ω, ENNReal.ofReal (Real.exp (2*θ * H₄ ω)) ∂P) ≤ ENNReal.ofReal C₄) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * G w z (N ω, marks (M ω)))) ∂P) ≤
      ENNReal.ofReal (1 - δ / 2) := by
  have hA := (Budget.exp mH hc.le bH).scale
    (Real.exp_pos (-(θ * (p-l) * (ζ/4)))).le
  have hB := (Budget.exp m₂ hc₂.le b₂).scale (Real.exp_pos (-(θ * L / 2))).le
  have hD := (Budget.exp mY (sub_nonneg.mpr hd.le) bY).scale
    (Real.exp_pos (θ * (p+l) * e)).le
  have hF := ((Budget.exp m₄ hc₄.le b₄).scale ha.le).add
    ((Budget.event hE hP).scale (one_div_pos.mpr ha).le)
  refine (((hA.add hB).add hD).add hF).finish ?_ ?_
  · filter_upwards [search_event hm.1,aY,aH,a₂,a₄] with ω hω hy hf hu hq
    exact loss_exp hθ ha (loss_cover hb hζ hz hl hp he
      (hg.best w z (N ω) (marks (M ω)) hω.1).1 (hconf ω) hy hf hu hq)
  · linarith only [h₁,h₂,h₃,h₄]

end TetrominoDeposition.Cell.PhysicalStrictDrop
