/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Choose the strip width,
then the prices, then a common age with strict loss. Adapted from Cell.PhysicalStrictDrop
modules Loss and Selection.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofStripCost
public import TetrominoDeposition.Sh.UprightRatiosProofConfinement
public import TetrominoDeposition.Sh.UprightRatiosProofPartition

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Drop

open Cell Endgame Function Cell.PhysicalStrictDrop
open scoped ENNReal

/-- Add the four bounds at one deterministic slab and centre. The upper
displacement test uses the same exceptional set as the strip test. -/
lemma slab_loss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {G : Reader} {w t : Time}
    {v b ζ p l θ δ z K C C₂ C₄ L e ε a : ℝ}
    (hm : Clocks P N) (hg : Reads G t v b ζ p l)
    (hb : 0 < b) (hζ : 0 < ζ) (hz : ζ < 1/8) (hl : 0 < l) (hp : l < p)
    (hθ : 0 < θ) (_hδ : 0 < δ) (hd : δ < 1) (he : 0 < e)
    (hc : 0 < C) (hc₂ : 0 < C₂) (hc₄ : 0 < C₄) (ha : 0 < a)
    (h₁ : Real.exp (-(θ * (p-l) * (ζ/4))) * C ≤ δ/8)
    (h₂ : Real.exp (-(θ * L / 2)) * C₂ ≤ δ/8)
    (h₃ : Real.exp (θ * (p+l) * e) * (1-δ) ≤ 1-δ + δ/8)
    (h₄ : a * C₄ + (1/a) * ε ≤ δ/8)
    {E : Set Ω} (hE : MeasurableSet E) (hP : P.real E ≤ ε)
    (hconf : ∀ ω ∉ E, ∀ (x y q : ℤ) (cs : List ℤ),
        Route (N ω) Upright.M w y (Ioc w (w+t)) cs x q →
        |(y:ℝ) - z| ≤ ζ * b^2 →
        -L ≤ ((q:ℝ) - (t:ℝ)*v)/b →
        1-ζ/4 ≤ ((x:ℝ)-y)/b^2 →
        inPhysicalStrip (N ω) Upright.M w t z b ζ cs x y q ∧
          ((x:ℝ)-y)/b^2 ≤ 1+e)
    {Y H H₂ H₄ : Ω → ℝ} (mY : Measurable Y)
    (aY : ∀ᵐ ω ∂P, IsGreatest (physicalStripValues (N ω) Upright.M w t z v b ζ K) (Y ω))
    (bY : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y ω)) ∂P) ≤ ENNReal.ofReal (1-δ))
    (mH : Measurable H)
    (aH : ∀ᵐ ω ∂P, ∀ x y q : ℤ, q ∈ weightsAt (N ω) Upright.M w (w+t) x y →
      |(y:ℝ) - z| ≤ b^2 → ((q:ℝ)-(t:ℝ)*v)/b ≤ H ω)
    (bH : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * H ω)) ∂P) ≤ ENNReal.ofReal C)
    (m₂ : Measurable H₂)
    (a₂ : ∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) Upright.M w t v b (2*(p+l)) z → u ≤ H₂ ω)
    (b₂ : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ/2 * H₂ ω)) ∂P) ≤ ENNReal.ofReal C₂)
    (m₄ : Measurable H₄)
    (a₄ : ∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) Upright.M w t v b (p+l) z → u ≤ H₄ ω)
    (b₄ : (∫⁻ ω, ENNReal.ofReal (Real.exp (2*θ * H₄ ω)) ∂P) ≤ ENNReal.ofReal C₄) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * G w z (N ω, Upright.M))) ∂P) ≤
      ENNReal.ofReal (1 - δ / 2) := by
  have hA := (Budget.exp mH hc.le bH).scale
    (Real.exp_pos (-(θ * (p-l) * (ζ/4)))).le
  have hB := (Budget.exp m₂ hc₂.le b₂).scale (Real.exp_pos (-(θ * L / 2))).le
  have hD := (Budget.exp mY (sub_nonneg.mpr hd.le) bY).scale
    (Real.exp_pos (θ * (p+l) * e)).le
  have hF := ((Budget.exp m₄ hc₄.le b₄).scale ha.le).add
    ((Budget.event hE hP).scale (one_div_pos.mpr ha).le)
  refine (((hA.add hB).add hD).add hF).finish ?_ ?_
  · filter_upwards [search_event hm,aY,aH,a₂,a₄] with ω hω hy hf hu hq
    exact loss_exp hθ ha (loss_cover hb hζ hz hl hp he
      (hg.best w z (N ω) Upright.M hω.1).1 (hconf ω) hy hf hu hq)
  · linarith only [h₁,h₂,h₃,h₄]

/-- The strip parameters precede both prices. The two strong estimates
then determine the last tolerances and a common cutoff for confinement. -/
lemma select_age.{u} {v B : ℝ → ℝ} (data : Data.{u} v B) (hno : ¬ StrictDrop B) :
    ∃ (t : Time) (ζ p l θ δ r : ℝ) (G : Reader),
      0 < (t:ℝ) ∧ 0 < ζ ∧ 1 < p ∧ 0 < l ∧ 0 < θ ∧ 0 < r ∧ r < 1 ∧
      rate θ δ l ζ = ENNReal.ofReal r ∧ Reads G t (v 0) (B t) ζ p l ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → Loss P N G θ δ := by
  obtain ⟨K,ζ,θ,δ,C,T,_,hz,hz',ht,hd,hd',hc,_,hstrip⟩ :=
    Strip.strip_cost data
  obtain ⟨l,r,hl,hr,hr',hrate⟩ := choose_change ht hd hd' hz
  obtain ⟨p,hp,hpl,h₁⟩ := choose_price (C := C) ht hd hz hl
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,strong,_⟩ := Modulus.estimates data
  obtain ⟨C₂,T₂,hc₂,_,hlo⟩ := strong (2*(p+l)) (θ/2) (by positivity) (by positivity)
  obtain ⟨C₄,T₄,hc₄,_,hex⟩ := strong (p+l) (2*θ) (by positivity) (by positivity)
  obtain ⟨L,e,ε,a,hL,he,hε,ha',h₂,h₃,h₄⟩ :=
    choose_tolerance (C₂ := C₂) ht hd hd' hp₀ hl hc₄
  obtain ⟨T₁,hwide⟩ := PhysicalConfinement.wide_strip data.scale.2.2.2.1 hz
  obtain ⟨t,hage,hconf⟩ := Strip.confinement data hno
    ζ L e ε (max (max T T₁) (max T₂ T₄)) hz hz' hL he hε
  simp only [max_le_iff] at hage
  obtain ⟨h0,⟨hT,hT₁⟩,hT₂,hT₄⟩ := hage
  have hpos := zero_lt_one.trans_le h0
  have hb := data.scale.1 _ hpos
  obtain ⟨G,hg⟩ := reader_exists t (v 0) (B t) ζ p l hb (hwide t hT₁).le hl
  refine ⟨t,ζ,p,l,θ,δ,r,G,hpos,hz,hp,hl,ht,hr,hr',hrate,hg,?_⟩
  intro Ω _ P _ N hm w z
  obtain ⟨E,hE,hP,hgood⟩ := hconf Ω P N hm w z
  obtain ⟨Y,hY⟩ := hstrip Ω P N hm w t hT
  obtain ⟨my,ay,_,_,by',H,mh,ah,bh⟩ := hY z
  obtain ⟨H₂,m₂,a₂,b₂⟩ := hlo Ω P N hm z w t hT₂
  obtain ⟨H₄,m₄,a₄,b₄⟩ := hex Ω P N hm z w t hT₄
  exact slab_loss hm hg hb hz hz' hl hpl ht hd hd' he hc hc₂ hc₄ ha'
    h₁ h₂ h₃ h₄ hE hP hgood my ay by' mh ah bh m₂ a₂ b₂ m₄ a₄ b₄

end Drop

end TetrominoDeposition.Sh.Upright.Ratios
