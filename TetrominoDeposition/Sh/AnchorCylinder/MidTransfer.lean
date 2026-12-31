/- Le Chen. Square V.3. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.MidCost
public import TetrominoDeposition.Sh.AnchorCylinder.SpliceLaw
public import TetrominoDeposition.Mix.Spread.Shift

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

namespace Midpoint
open LocalPrice

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {δ : ℝ}

lemma sections {A : Set (Ω × Ω)} {U : Set Ω} (hd : 0 < δ)
    (ha : MeasurableSet A) (hu : MeasurableSet U) (hc : P.real U ≤ δ/2)
    (he : ∀ᵐ x ∂P, x ∉ U → P.real (Prod.mk x ⁻¹' A) ≤ δ/2) :
    (P.prod P).real A ≤ δ := by
  let F := (Prod.fst : Ω × Ω → Ω) ⁻¹' U
  have hF : (P.prod P).real F ≤ δ/2 := by
    unfold F
    rwa [measurePreserving_fst.measureReal_preimage hu.nullMeasurableSet]
  have hB : (P.prod P).real (A \ F) ≤ δ/2 := by
    apply Cell.Chord.section_cost (ha.diff (measurable_fst hu)).nullMeasurableSet (by positivity)
    filter_upwards [he] with x hx
    by_cases h : x ∈ U
    · rw [show Prod.mk x ⁻¹' (A \ F) = ∅ from
        eq_empty_of_forall_notMem fun _ hy => hy.2 h,measureReal_empty]
      positivity
    exact (measureReal_mono (s₁ := Prod.mk x ⁻¹' (A \ F)) fun _ hy => hy.1).trans (hx h)
  refine (measureReal_mono ?_).trans ((measureReal_union_le F (A \ F)).trans
    ((add_le_add hF hB).trans_eq (add_halves _)))
  exact fun _ h => or_iff_not_imp_left.mpr fun h' => ⟨h,h'⟩

/-- Charge the ordinary-interval exception on the resampled field itself.
The section bounds need no joint choice of exceptional middle sets. -/
lemma transfer {s t : ℝ} (hn : Clocks P N) (hst : s ≤ t) (ht : t ≤ 0)
    (hd : 0 < δ) {A : Set Counts} (ha : MeasurableSet A) {B : Counts → Prop}
    (hb : ∀ (M : Ω × Ω → Counts), Clocks (P.prod P) M →
      (P.prod P).real {w | B (M w)} ≤ δ/2)
    {U : Set Ω} (hu : MeasurableSet U) (hc : P.real U ≤ δ/2/2)
    (he : ∀ x ∉ U, good (N x) → ∃ E : Set Ω, P.real E ≤ δ/2/2 ∧
      ∀ y ∉ E, ∀ n, Splice n (N x) (N y) s t → ¬ B n → n ∉ A) :
    P.real (N ⁻¹' A) ≤ δ := by
  let M := strip N s t
  obtain ⟨hm,hl,hsp⟩ := strip_law hn hst ht
  have hM : Clocks (P.prod P) M :=
    Mix.Spread.clocks_transfer hn hm (hsp.mono fun _ hw => hw.1.1) hl
  let D := {w | B (M w)}
  let F := toMeasurable (P.prod P) D
  have hF : (P.prod P).real F ≤ δ/2 := by
    rw [measureReal_def,measure_toMeasurable]
    exact hb M hM
  have hV : (P.prod P).real ((M ⁻¹' A) \ F) ≤ δ/2 := by
    apply sections (half_pos hd) ((hm ha).diff (measurableSet_toMeasurable _ _)) hu hc
    filter_upwards [Measure.ae_ae_of_ae_prod hsp,(depth_and_good hn).2] with x hx hg hout
    obtain ⟨E,hE,hc'⟩ := he x hout hg
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hE
    filter_upwards [hx] with y hy hmem
    exact by_contra fun hne => hc' y hne _ hy
      (fun h => hmem.2 (subset_toMeasurable (P.prod P) D h)) hmem.1
  have hlaw : P.real (N ⁻¹' A) = (P.prod P).real (M ⁻¹' A) := by
    unfold Measure.real M
    rw [← Measure.map_apply hm ha,hl,Measure.map_apply hn.1 ha]
  rw [hlaw]
  refine (measureReal_mono ?_).trans ((measureReal_union_le F _).trans
    ((add_le_add hF hV).trans_eq (add_halves _)))
  exact fun _ h => or_iff_not_imp_left.mpr fun h' => ⟨h,h'⟩

end Midpoint

end TetrominoDeposition.Sh.AnchorCylinder
