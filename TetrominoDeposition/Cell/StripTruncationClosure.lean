/-
Le Chen. Truncation of the weighted strip covariance on the original film. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTruncationAverage
public import TetrominoDeposition.Cell.StripReadbackClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripTruncation

private lemma fresh_two {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Catalogue}
    {X : Film → Film → Film} {U : Film → ℝ} {V : Film → Catalogue → ℝ} {B : ℝ}
    (ht : MeasurePreserving tape ρ μ)
    (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ) (hu : Measurable U)
    (he : ∀ f g, U (X f g) = V f (tape g))
    (hb : ∀ᵐ f ∂ρ, ∀ᵐ x ∂μ, |V f x| ≤ 4*B) : MemLp U 2 ρ := by
  have bu : ∀ᵐ f ∂ρ, |U f| ≤ 4*B := by
    apply StripIntegral.from_sections hx hu
    filter_upwards [hb] with f hf
    filter_upwards [ht.quasiMeasurePreserving.ae hf] with g h
    rw [he]
    exact h
  exact MemLp.of_bound hu.aestronglyMeasurable (4*B)
    (by simpa only [Real.norm_eq_abs] using bu)

private lemma diagonal {V : Film → Catalogue → ℝ} {Y : Film → Catalogue}
    (hm : Measurable (uncurry V)) (hy : Measurable Y) :
    Measurable (fun f => V f (Y f)) ∧ ∀ f, Measurable (V f) :=
  ⟨hm.comp (measurable_id.prodMk hy), fun f =>
    hm.comp (show Measurable (fun x : Catalogue => (f,x)) from measurable_prodMk_left)⟩

private lemma reader_two {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Catalogue}
    (ht : MeasurePreserving tape ρ μ)
    {X : Film → Film → Film} (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    {G : Film → ℝ} {A : Film → Catalogue → ℝ} (hg : MemLp G 2 ρ)
    (ma : Measurable (uncurry A)) (eg : ∀ f g, G (X f g) = A f (tape g)) :
    MemLp (uncurry A) 2 (ρ.prod μ) := by
  have hp := (MeasurePreserving.id ρ).prod ht
  rw [← hp.map_eq, memLp_map_measure_iff ma.aestronglyMeasurable hp.measurable.aemeasurable]
  exact (hg.comp_measurePreserving hx).ae_eq (Eventually.of_forall fun p => eg p.1 p.2)

theorem stripTruncation : StripTruncation := by
  intro α ρ _ hc a l v hv μ X Y R W L K B hW hB w G Z hw hw₀ hwX hg hg₂ hz hb V h0 D U S Q Δ e
  have ht : MeasurePreserving tape ρ μ := ⟨tape_meas, rfl⟩
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hi : iIndepFun wholeRow μ := film_rows_indep hc
  have hs : StripInvariant μ W := by
    unfold μ
    rw [← record_tape]
    exact strips_invariant hc W
  have hr := stripRefresh α ρ hc a l v
  have hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ := hr.2.2.1
  have read := hr.2.2.2.1
  have info := stripReadback a l v hv α ρ hc W L B Z hW hB hz hb
  have hm : Measurable (uncurry V) := info.1
  have bounds := info.2.1
  have dif := info.2.2
  have eu (f g : Film) : U (X f g) = V f (tape g) :=
    StripClip.average_refresh a l v hv W L Z f g
  have hy : Measurable Y := tape_meas.comp ((winds_mp hc v).measurable.comp (late_meas a))
  have hdiag := diagonal (V := V) hm hy
  have hu : Measurable U := hdiag.1
  have hu₂ : MemLp U 2 ρ := by
    apply fresh_two (V := V) ht hx hu eu (B := B)
    filter_upwards [bounds] with f hf
    exact hf.2.mono fun _ h => h.trans (by linarith only [hB])
  have hd (i : ℤ) : MemLp (D i) 2 ρ := by
    apply fresh_two (V := fun f => stripDiff μ W (V f) i) ht hx (dif i).1 (dif i).2.1 (B := B)
    exact bounds.mono fun f h => stripDiff_bound hi W h.2 i
  have hΔ : MemLp Δ 2 Q := change_two hx (spliceRows_mp ht hi S) hg₂
  refine ⟨hΔ, hu₂, ?_, ?_⟩
  · have hz₂ : MemLp (Z ∘ R) 2 ρ :=
      MemLp.of_bound (hz.comp (frames_meas.prodMk flags_meas)).aestronglyMeasurable (2*B)
        (by simpa only [Real.norm_eq_abs,comp_apply] using hb)
    exact energy (U := U) (Z := Z ∘ R) (B := B) (L := L) (J := fun f => Z ∘ readChild a l v f) ht hx hs hu₂ hz₂
      (fun f => hz.comp (hr.2.1 f)) (bounds.mono fun _ h => h.1)
      (fun f g => congrArg Z (read f g).symm) eu
  · let A := fun f => G ∘ readChild a l v f
    have eg (f g : Film) : (G ∘ R) (X f g) = A f (tape g) :=
      congrArg G (read f g).symm
    have joint := reader_two (A := A) ht hx hg₂ (hg.comp hr.1) eg
    refine integrate (G := G ∘ R) (U := U) (Δ := Δ) (D := D) (K := K) hx hg₂ hw hw₀ hu₂ hd hΔ ?_
    filter_upwards [section_two joint,bounds,h0,hw₀,hwX] with f ha h hf hwf he
    have mv : Measurable (V f) := hdiag.2 f
    exact StripTruncation.slice (w := w) (X := X) (G := G ∘ R) (D := D) (U := U) (A := A f)
      (V := V f) hc hW hB K f (hg.comp (hr.2.1 f))
      ha mv h.2 hf hwf he (eg f) (eu f) (fun i => (dif i).2.1 f)

end TetrominoDeposition.Cell
