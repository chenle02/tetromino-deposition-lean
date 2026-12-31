/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Slab

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace LocalPrice

open Cell Cell.Competition Cell.BoxRedraw
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time}

def swapAt (N : Ω → Counts) (J : Set ℤ) (a b : Time) (w : Ω × Ω) : Counts :=
  mix J a b (N w.1) (N w.2)

lemma swap_meas (hc : Clocks P N) (J : Set ℤ) (a b : Time) :
    Measurable (swapAt N J a b) := by
  have mx := clocks_meas (Mix.plain_clocks hc)
  exact countsOf_meas.comp ((redraw_meas J a b).comp
    ((mx.comp measurable_fst).prodMk (mx.comp measurable_snd)))

/-- The same sample pair works for an infinite strip and a bounded
box. Good clocks are proved on actual samples, before using Fubini. -/
lemma swap_law (hc : Clocks P N) (J : Set ℤ) (hab : a ≤ b) :
    (P.prod P).map (swapAt N J a b) = P.map N ∧
    ∀ᵐ w ∂P.prod P, good (N w.1) ∧ good (N w.2) ∧ good (swapAt N J a b w) ∧
      ∀ i t, ring (swapAt N J a b w) i t ↔
        if i ∈ J ∧ t ∈ Icc a b then ring (N w.2) i t else ring (N w.1) i t := by
  have h := Mix.plain_clocks hc
  let X := clocksOf N (fun _ => allSticky)
  let Y := fun w : Ω × Ω => redraw J a b (X w.1) (X w.2)
  have mx := clocks_meas h
  have my : Measurable Y := (redraw_meas J a b).comp
    ((mx.comp measurable_fst).prodMk (mx.comp measurable_snd))
  have r := (depth_and_good hc).2.and (ae_all_iff.mpr fun i => quiet_at hc i a)
  constructor
  · change (P.prod P).map (countsOf ∘ Y) = _
    rw [← Measure.map_map countsOf_meas my,show
      (P.prod P).map Y = P.map X from redraw_law h J hab,Measure.map_map countsOf_meas mx]
    apply Measure.map_congr
    filter_upwards [r] with w hw
    exact countsOf_field hw.1.1 allSticky
  have p₁ := Measure.quasiMeasurePreserving_fst (ν := P) |>.ae r
  have p₂ := Measure.quasiMeasurePreserving_snd (μ := P) |>.ae r
  filter_upwards [p₁,p₂,Slab.redraw_real h J hab a] with w h₁ h₂ hr
  obtain ⟨x,B,hx,_,(he : Y w = fieldOf x B)⟩ := hr
  have hg : good (swapAt N J a b w) := by
    change good (countsOf (Y w))
    rwa [he,countsOf_field hx.1]
  exact ⟨h₁.1,h₂.1,hg,mix_ring hab h₁.1.1 h₂.1.1 h₁.2 h₂.2 hg⟩

def strip (N : Ω → Counts) (s t : ℝ) :=
  swapAt N univ (-t).toNNReal (-s).toNNReal

lemma reverse_mem {s t : ℝ} (ht : t ≤ 0) (hs : s ≤ t) (v : Time) :
    v ∈ Icc (-t).toNNReal (-s).toNNReal ↔ -(v:ℝ) ∈ Icc s t := by
  simp only [mem_Icc,← NNReal.coe_le_coe,Real.coe_toNNReal _ (neg_nonneg.mpr ht),
    Real.coe_toNNReal _ (neg_nonneg.mpr (hs.trans ht))]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem strip_law (hc : Clocks P N) {s t : ℝ} (hs : s ≤ t) (ht : t ≤ 0) :
    Measurable (strip N s t) ∧ (P.prod P).map (strip N s t) = P.map N ∧
    ∀ᵐ w ∂P.prod P, Splice (strip N s t w) (N w.1) (N w.2) s t := by
  obtain ⟨hl,h⟩ := swap_law hc univ (Real.toNNReal_mono (neg_le_neg hs))
  refine ⟨swap_meas hc _ _ _,hl,?_⟩
  filter_upwards [h] with w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw
  refine ⟨h₃,h₁,h₂,fun i v => ?_⟩
  simpa only [strip,mem_univ,true_and,reverse_mem ht hs v] using h₄ i v

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
