/-
Le Chen. Only range failure in one of the two marginals can change the ramp. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementReplay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReplacement

open StripAgreement

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {T a l : Time} {ν u r : ℝ} {W K j i : ℕ} {v : SlideList} {H : Finset Time}

lemma failure (hc : MarkedClocks α ρ frames flags) (hi : i < j)
    (hj : (j:Time)*l = T) (ha : (i:Time)*l = a) (hr : r < (K:ℝ)*W)
    (hk : ∀ t ∈ Ioc 0 l, t ∉ H → kickAt v t = ⌊-ν*((T:ℝ)-a)+ν*t⌋)
    {E : Set Film} (hm : MeasurableSet E) (hb : ∀ f ∉ E, bounded T a l u ν r j i f)
    (b : Bool) (m z q : ℝ) :
    let Y := StripTruncation.change (refreshChild a l v) (retainedRows W K) (reader T u b m z q)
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
  have hfg : ∀ᵐ f ∂ρ, readyFilm f ∧ regular (frames f) :=
    (film_ready hc).and (regular_ae hc.1)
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

end StripReplacement

end TetrominoDeposition.Cell
