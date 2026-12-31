/-
Le Chen. P:sh-chord A4b. The two exceptional marginals. Book, Chapters 14 and 20. Adapted from
Cell/StripReplacementFailure and StripReplacementClosure.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Joint
public import TetrominoDeposition.Sh.Chord.MedianIteration.Retention.Replay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList kickAt retainedRows)

namespace Marked

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

variable {T a l : Time} {ν u r : ℝ} {W K j i : ℕ} {v : SlideList} {H : Finset Time}

lemma failure (hc : Inputs μ ρ frames flags) (hi : i < j)
    (hj : (j:Time)*l = T) (ha : (i:Time)*l = a) (hr : r + 4 < (K:ℝ)*W)
    (hk : ∀ t ∈ Ioc 0 l, t ∉ H → kickAt v t = ⌊-ν*((T:ℝ)-a)+ν*t⌋)
    {E : Set Film} (hm : MeasurableSet E) (hb : ∀ f ∉ E, bounded T a l u ν r j i f)
    (b : Bool) (m z q : ℝ) :
    let Y := change (refreshChild a l v) (retainedRows W K) (rampReader T u b m z q)
    (ρ.prod (ρ.prod ρ)).real {p | Y p ≠ 0} ≤ 2 * ρ.real E := by
  intro Y
  let A := retainedRows W K
  let Q := ρ.prod (ρ.prod ρ)
  let X := refreshChild a l v
  let F := fun p : Film × Film × Film => X p.1 p.2.1
  let G := fun p : Film × Film × Film => X p.1 (spliceRows A p.2)
  have h₁ : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd Q (ρ.prod ρ) := measurePreserving_snd
  have hs := splice_mp hc A
  have hx := refreshChild_mp hc a l v
  have hf : MeasurePreserving F Q ρ := hx.comp ((MeasurePreserving.id ρ).prod h₁)
  have hg : MeasurePreserving G Q ρ := hx.comp ((MeasurePreserving.id ρ).prod hs)
  have hfg : ∀ᵐ f ∂ρ, MarkReplace.readyFilm f ∧ regular (frames f) :=
    (search_event hc.1).and (regular_ae hc.1)
  have ha' := aligned_ae hc hk
  refine le_trans (real_event_le ?_) ((measureReal_union_le (F ⁻¹' E) (G ⁻¹' E)).trans ?_)
  · filter_upwards [hf.quasiMeasurePreserving.ae hfg, hg.quasiMeasurePreserving.ae hfg,
      (h₁.comp h₂).quasiMeasurePreserving.ae ha', (hs.comp h₂).quasiMeasurePreserving.ae ha']
      with p hF hG h₁' h₂' hy
    by_contra hn
    have he := exterior (T := T) (a := a) (l := l) (v := v) (ν := ν) (W := W)
      (K := K) p.1 p.2 ⟨hF.2,h₁'⟩ ⟨hG.2,h₂'⟩
    exact hy (sub_eq_zero.mpr (unchanged hF.1 hG.1 hi hj ha hr
      (hb (F p) (fun h => hn (Or.inl h))) (hb (G p) (fun h => hn (Or.inr h))) he b m z q))
  rw [hf.measureReal_preimage hm.nullMeasurableSet,
    hg.measureReal_preimage hm.nullMeasurableSet,two_mul]

end Marked

open Marked

theorem markStripReplacement : MarkStripReplacement := by
  refine ⟨refreshChild_tape, spliceRows_tape, ?_⟩
  intro μ _ ρ _ hc T a l v hv _ht u b m z q M R π C S h X G Q Δ
  refine ⟨changed_excess hc hv h, ?_⟩
  intro j i W K ν r hi hj ha _hw _hr hr ⟨H,hk⟩ E hm hb Y
  have hp := failure hc hi hj ha hr hk hm (u := u) hb b m z q
  obtain ⟨hy,h₂,hx⟩ := changed_excess hc hv h (retainedRows W K)
  exact ⟨hp,StripReplacement.cost hy h₂ hx hp⟩

end TetrominoDeposition.Sh.Link
