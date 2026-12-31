/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TranslateEstimate
public import TetrominoDeposition.Cell.PrescribedSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma comparison_epoch (hα : 0 < (α:ℝ)) (hc : MarkedClocks α ρ frames flags) :
    let v := velocity ρ frames (marks ∘ flags)
    ∀ a c : ℝ, 0 < a → 0 < c → leftRate v a < (α:ℝ) →
    (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
      ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
      let H := powers B K ζ
      K ∈ usable ρ frames flags H a (momentOrder B) →
      ∀ w r, Relevant H v a w T r →
        IntervalData ρ H v a w X (periodRatio B) (base B) r (momentOrder B) C T := by
  intro v a c ha h₀ h₁ h₂
  obtain ⟨C,hC,hg⟩ := partitionRanges α hα Film ρ frames flags hc a c ha h₀ h₁ h₂
  refine ⟨C,hC,?_⟩
  filter_upwards [hg,eventually_ge_atTop (2040000:ℝ)] with B hb hB
  have hb' : 204000 ≤ B := by linarith only [hB]
  have hq : 8 ≤ momentOrder B := (moment_large (K:=1) (ζ:=1) hb').1
  have hi := prescribed α hα Film ρ frames flags hc a c (momentOrder B) ha h₀ hq h₁ h₂
  filter_upwards [hb,hi,range_cutoff v a (periodRatio B)] with X hg' hp ht
  intro T hT K ζ hK hz hz' H hk w r hw
  have hv := cell_convex hc
  have hf := cell_even hc
  have hx : Relevant H v a w X r := hT ▸ hw
  have ho := range_order hB hK hz hz'
  have he : 2 ≤ base B := by linarith only [(base_multiple hB).2.1]
  have hframe (L : ℝ) := window_frame (L:=L) hv hf hB hK hz hz' ht hx
  have hg'' := hg' K ζ hK hz hz' hk w r hx
  refine ⟨ho,he,delta_small hb',hw.1,hw.2.2.1,hv,hf,hT,ht.time,hC,?_,?_,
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
    rw [hT,← marks_flags f]
    exact hF' f hf'
  · intro s hs x
    rw [hT] at hs ⊢
    exact (hg'' s hs).1 0 x
  intro s hs E hE hE' x y hxy
  have h₃ := hframe (L:=s) hs
  have h₄ := (numericalScales B K ζ hb' hK hz hz' v hv hf a w X hw.1 ht.time ht.tiny
    r hw.2.2.1).2 hx
  obtain ⟨h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := link_conditions h₃ hs.1 (h₄.2.2.2 s hs).2.1 hE'
  have h₁₂ := (hp H ho.valid ho.tau ho.piece hk 0 s w _ E hw.1 h₅ h₆ h₇ h₈ h₉ hE
    h₁₀ h₁₁ x y hxy).2
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (h₁₂.trans (uniform_bill h₃ hE hE'))
  intro f h
  simpa only [links,joinFailure,mem_ofPred_eq,zero_add,Function.comp_apply,marks_flags] using
    (show ¬ links f s v a (base B*heightScale H v a w s r) x y from h)

end Chord

end TetrominoDeposition.Cell
