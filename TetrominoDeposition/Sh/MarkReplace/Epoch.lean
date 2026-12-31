/-
Le Chen. P:sh-chord A3, Chapter 20. Intersect the MarkRanges and MarkPrescribed cutoffs on the
canonical model before choosing K, ζ, w or r. The grid uses a left supporting slope. Adapted
from Cell/ComparisonEpoch.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Estimates
public import TetrominoDeposition.Sh.MarkReplace.Bill
public import TetrominoDeposition.Sh.MarkRanges.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (powers momentOrder Relevant periodRatio base moment_large range_order base_multiple delta_small
  supportedAt leftRate left_support heightScale)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma comparison_epoch [IsProbabilityMeasure μ] (hμ : 0 < chordClock μ)
    (hc : Inputs μ ρ frames labels) (o : ℝ) :
    let v := centred (velocity ρ frames labels) o
    ∀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ → Margin v a κ c →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
      ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
      let H := powers B K ζ
      K ∈ markUsable ρ frames labels o H a (momentOrder B) →
      ∀ w r, Relevant H v a w T r →
        IntervalData ρ H v o a w X (periodRatio B) (base B) r (momentOrder B) C T := by
  intro v a κ c ha h₀ h₁ h₂
  obtain ⟨C,hC,hg⟩ := markRanges μ hμ Film ρ frames labels hc o a κ c ha h₀ h₁ h₂
  refine ⟨C,hC,?_⟩
  filter_upwards [hg,eventually_ge_atTop (2040000:ℝ)] with B hb hB
  have hb' : 204000 ≤ B := by linarith only [hB]
  have hq : 8 ≤ momentOrder B := (moment_large (K:=1) (ζ:=1) hb').1
  have hi := (markPrescribedAndMany slopeInterval Speed.comparison).1 μ hμ Film ρ
    frames labels hc o a κ c (momentOrder B) ha h₀ hq h₁ h₂
  filter_upwards [hb,hi,MarkRanges.cutoff v a (periodRatio B)] with X hg' hp ht
  intro T hT K ζ hK hz hz' H hk w r hw
  have hv : ConvexOn ℝ univ v := Track.convex (speed_convex hc .output) o
  have hx : Relevant H v a w X r := hT ▸ hw
  have ho := range_order hB hK hz hz'
  have he : 2 ≤ base B := by linarith only [(base_multiple hB).2.1]
  have hframe (L : ℝ) := MarkRanges.window_data (L:=L) hv hB hK hz hz' ht hx
  have hg'' := hg' K ζ hK hz hz' hk w r hx
  refine ⟨ho,he,delta_small hb',hw.1,hw.2.2.1,hv,hT,ht.time,hC,?_,?_,
    fun s => hframe (L:=s),?_⟩
  · intro s hs j hj hL
    rw [hT] at hs hL
    have hν : supportedAt v w (leftRate v w) := by
      intro y
      linarith only [left_support hv w y]
    obtain ⟨F,_,hF,hF'⟩ := (hg'' s hs).2 _ hν j hj hL
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hF
    intro f h
    by_contra hf'
    apply h
    rw [hT]
    exact hF' f hf'
  · intro s hs x
    rw [hT] at hs ⊢
    exact (hg'' s hs).1 0 x
  intro s hs E hE hE' x y hxy
  have h₃ := hframe (L:=s) hs
  obtain ⟨h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := link_conditions_convex h₃ hs.1 hE'
  have h₁₂ := (hp H ho.valid ho.tau ho.piece hk 0 s w _ E hw.1 h₅ h₆ h₇ h₈ h₉ hE
    h₁₀ h₁₁ x y hxy).2
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (h₁₂.trans (uniform_bill_convex h₃ hE hE'))
  intro f h
  simpa only [links,tiltMissed,mem_ofPred_eq,zero_add,labels] using
    (show ¬ links f s v o a (base B*heightScale H v a w s r) x y from h)

end TetrominoDeposition.Sh.Link.MarkReplace
