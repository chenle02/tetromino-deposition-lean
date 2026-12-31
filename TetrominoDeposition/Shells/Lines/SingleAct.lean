/-
Le Chen. The change of one box. It has the event asked for, almost surely, and it reads
the clocks of the strip only. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Actual

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Insertion

universe v

variable {I : Type} [Fintype I] {read : Reader} {k : Request → Rule} {r : I → Request}
  {o : I → Origin} {J : Finset I} {lo hi : ℝ}

omit [Fintype I] in
theorem alone (r : I → Request) (o : I → Origin) (i : I) : Compatible r o {i} := by
  intro j hj l hl h
  exact (h ((Finset.mem_singleton.mp hj).trans (Finset.mem_singleton.mp hl).symm)).elim

omit [Fintype I] in
/-- Equal clocks on the strip give equal draws. -/
theorem draw_agree (he : Extraction read) (hr : ∀ i, 0 < (r i).band.span)
    (hQ : ∀ i t y, Inside (r i).band (o i) t y → t ∈ Ioo lo hi) {X Y : Clock}
    (h : Agree (Region.mk lo hi univ) X.1 Y.1) (u : Seeds I) :
    draw read k r o X.1 u = draw read k r o Y.1 u := by
  have hc (i : I) : read (r i).band (o i) X.1 = read (r i).band (o i) Y.1 := by
    have hp := (he (r i).band (hr i)).2 (o i)
    refine Common.proper_ext (hp X.1 X.2).1 (hp Y.1 Y.2).1 fun t z => ?_
    have hg (Z : Clock) : Holds (read (r i).band (o i) Z.1) t z ↔
        Added (o i) (read (r i).band (o i) Z.1) (t+(o i).1) (z.1+(o i).2,z.2) := by
      simp only [Added,add_sub_cancel_right]
    rw [hg X,hg Y,Split.added_read he (hr i) X.2,Split.added_read he (hr i) Y.2]
    refine and_congr_right fun hi => ?_
    exact h _ (Ioo_subset_Icc_self (hQ i _ _ hi)) _ trivial
  funext i
  simp only [draw,hc]

omit [Fintype I] in
/-- The change reads the strip, and equal clocks there stay equal there. -/
theorem act_agree (he : Extraction read) (hr : ∀ i, 0 < (r i).band.span)
    (hQ : ∀ i t y, Inside (r i).band (o i) t y → t ∈ Ioo lo hi) {X Y : Clock}
    (h : Agree (Region.mk lo hi univ) X.1 Y.1) (u : Seeds I) :
    (Applies read k r o J X.1 u ↔ Applies read k r o J Y.1 u) ∧
      (Applies read k r o J X.1 u → Agree (Region.mk lo hi univ)
        (act read k r o X (u,J)).1 (act read k r o Y (u,J)).1) := by
  have hd := draw_agree (k := k) he hr hQ h u
  have ha : Applies read k r o J X.1 u ↔ Applies read k r o J Y.1 u := by
    rw [applies_iff X.2,applies_iff Y.2,hd]
    refine and_congr_right fun hs => forall₂_congr fun i _ => forall₂_congr fun t z =>
      forall_congr' fun hp => forall_congr' fun w => not_congr ?_
    exact h t (Ioo_subset_Icc_self (hQ i _ _ (added_inside (hs.1 i) hp))) w trivial
  refine ⟨ha,fun hX t ht z hz => ?_⟩
  rw [hX.act,(ha.mp hX).act,(hX.adds X.2).2.2,((ha.mp hX).adds Y.2).2.2,h t ht z hz,hd]

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ] {θ : Measure Clock}

/-- The change of one box has its event. -/
theorem act_success (hf : FiniteChanges.{v} P f μ read k r) (hp : MeasurePreserving f P μ)
    (hθ : θ.map Subtype.val = μ) (i : I) {F : Set AxisZ} (hF : MeasurableSet F)
    (h : ∀ X, RegularAxis X →
      (∀ z, ¬ Launch X (o i).1 z ∧ ¬ Launch X ((o i).1+(r i).band.span) z) →
      X ∈ SuccessAt read (r i) (o i) → X ∈ F) :
    ∀ᵐ w ∂θ.prod (uniforms I), (act read k r o w.1 (w.2,{i})).1 ∈ F := by
  have : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mp
      (hθ ▸ inferInstance)
  have hm : Measurable (fun w : AxisZ × Seeds I => changed read k r o {i} w) :=
    (hf.1.2.2.1 {i}).2.comp (measurable_prodMk_left (x := o))
  have h₁ : ∀ᵐ w ∂P.prod (uniforms I), changed read k r o {i} (f w.1,w.2) ∈ F := by
    filter_upwards [(hf.2 o {i} (alone r o i)).2] with w hw
    obtain ⟨_,hy,_,hq,_,_,_,hs⟩ := hw
    exact h _ hy (hq i) (hs i (Finset.mem_singleton_self i)).1
  have h₂ := hp.prod (MeasurePreserving.id (uniforms I))
  have h₃ : ∀ᵐ w ∂μ.prod (uniforms I), changed read k r o {i} w ∈ F := by
    rw [← h₂.map_eq]
    exact (ae_map_iff h₂.measurable.aemeasurable (hm hF)).mpr h₁
  have h₄ : (θ.prod (uniforms I)).map (Prod.map Subtype.val id) = μ.prod (uniforms I) := by
    rw [← Measure.map_prod_map _ _ measurable_subtypeVal measurable_id,hθ,Measure.map_id]
  rw [← h₄] at h₃
  filter_upwards [ae_of_ae_map (measurable_subtypeVal.prodMap measurable_id).aemeasurable h₃,
    applies_ae hf hp hθ (alone r o i)] with w h₅ h₆
  rw [h₆.act]
  exact h₅

/-- The failure of the change of one box: not applied, or its event E or the test D fails. -/
def failed (read : Reader) (k : Request → Rule) (r : I → Request) (o : I → Origin) (i : I)
    (D : Set AxisZ) : Set (Clock × Seeds I) :=
  {w | ¬ Applies read k r o {i} w.1.1 w.2} ∪
    (fun w => (act read k r o w.1 (w.2,{i})).1) ⁻¹' Dᶜ

theorem failed_meas (hs : Sampling.{v} read k r) (i : I) {D : Set AxisZ}
    (hD : MeasurableSet D) : MeasurableSet (failed read k r o i D) := by
  have hv : Measurable (fun w : Clock × Seeds I => (w.1.1,w.2)) :=
    (measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd
  exact ((applies_meas hs o {i}).preimage hv).compl.union
    ((measurable_subtypeVal.comp (act_at_meas hs o {i})) hD.compl)

omit [Fintype I] in
theorem failed_agree (he : Extraction read) (hr : ∀ i, 0 < (r i).band.span)
    (hQ : ∀ i t y, Inside (r i).band (o i) t y → t ∈ Ioo lo hi) {X Y : Clock}
    (h : Agree (Region.mk lo hi univ) X.1 Y.1) (u : Seeds I) (i : I) {D : Set AxisZ}
    (hD : (Region.mk lo hi univ).Local (fun X => X ∈ D)) :
    (X,u) ∈ failed read k r o i D ↔ (Y,u) ∈ failed read k r o i D := by
  obtain ⟨h₁,h₂⟩ := act_agree (k := k) (J := {i}) he hr hQ h u
  by_cases ha : Applies read k r o {i} X.1 u
  · have hg := Iff.of_eq (hD _ _ (act read k r o X (u,{i})).2 (act read k r o Y (u,{i})).2 (h₂ ha))
    exact or_congr (not_congr h₁) (not_congr hg)
  · exact iff_of_true (.inl ha) (.inl (mt h₁.mpr ha))

/-- The density bound for a test which almost surely follows from its part A. -/
theorem failed_prob (hf : FiniteChanges.{v} P f μ read k r) (hp : MeasurePreserving f P μ)
    (hθ : θ.map Subtype.val = μ) (i : I) {F D : Set AxisZ} (hF : MeasurableSet F)
    (hD : MeasurableSet D) (h : ∀ X, RegularAxis X →
      (∀ z, ¬ Launch X (o i).1 z ∧ ¬ Launch X ((o i).1+(r i).band.span) z) →
      X ∈ SuccessAt read (r i) (o i) → X ∈ F) :
    (θ.prod (uniforms I)) (failed read k r o i (F ∩ D)) ≤
      (mass μ read (r i))⁻¹*P {ω | f ω ∉ D} := by
  have : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mp
      (hθ ▸ inferInstance)
  have h₁ : (θ.prod (uniforms I)) (failed read k r o i (F ∩ D)) ≤
      (θ.prod (uniforms I)) ((fun w => act read k r o w.1 (w.2,{i})) ⁻¹'
        (Subtype.val ⁻¹' Dᶜ)) := by
    refine measure_mono_ae ?_
    filter_upwards [act_success hf hp hθ i hF h,applies_ae hf hp hθ (alone r o i)]
      with w h₁ h₂ h₃
    rcases h₃ with h₃ | h₃
    · exact (h₃ h₂).elim
    · exact fun hd => h₃ ⟨h₁,hd⟩
  have h₂ := act_at_density hf hp hθ (alone r o i) (Subtype.val ⁻¹' Dᶜ)
  rw [Measure.map_apply (act_at_meas hf.1 o {i}) (measurable_subtypeVal hD.compl),
    Finset.prod_singleton,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
    ← Measure.map_apply measurable_subtypeVal hD.compl,hθ,
    ← hp.measure_preimage hD.compl.nullMeasurableSet] at h₂
  exact h₁.trans h₂

end TetrominoDeposition.Shells.Lines
