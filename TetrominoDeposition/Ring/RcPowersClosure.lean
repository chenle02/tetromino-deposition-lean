/-
Le Chen. T:rc-powers at every universe. Book, Chapters 1 and 17.
-/
module

public import TetrominoDeposition.Ring.RcPowersTarget
public import TetrominoDeposition.Endgame.MainTheorems
public import TetrominoDeposition.Cell.FilmModel
public import TetrominoDeposition.Cell.FilmSpeed
public import TetrominoDeposition.Ring.ModelClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.RcPowersTransfer

open Graphical TetrominoDeposition.Ring TetrominoDeposition.Ring.Crossover
universe u

/-- Lift a marked witness along the measurable equivalence with its ULift. -/
theorem inputs' {α : unitInterval} (h : InputsExist.{0} α) : InputsExist.{u} α := by
  obtain ⟨Ω, mΩ, P, hP, N, B, hB⟩ := h
  let e : ULift.{u} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  have hq : MeasurePreserving e (P.map e.symm) P := e.symm.measurePreserving_symm P
  have hprob : IsProbabilityMeasure (P.map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  exact ⟨ULift.{u} Ω, inferInstance, P.map e.symm, hprob, N ∘ e, B ∘ e, Cell.pull_marked hB hq⟩

variable {L : ℕ} [NeZero L] {S : Type u} [MeasurableSpace S] {P : Measure S} {S' : Type}
  [MeasurableSpace S'] {Q : Measure S'} {q : S → S'}

lemma var_pull (hq : MeasurePreserving q P Q) {X : S' → ℝ} (hX : Measurable X) :
    variance (fun ω => X (q ω)) P = variance X Q := by
  rw [← hq.map_eq, variance_map hX.aemeasurable hq.measurable.aemeasurable]; rfl

lemma mean_meas : Measurable (mean : Surface L → ℝ) := by unfold mean; fun_prop
lemma width_meas : Measurable (widthSq : Surface L → ℝ) := by unfold widthSq mean; fun_prop

/-- Pull back both rows, including all moment conditions and the overlap time. -/
lemma table_pull (hq : MeasurePreserving q P Q) {F : S' → Surface L} (hF : Measurable F) {c C t : ℝ}
    (h : table Q F c C t) : table P (fun ω => F (q ω)) c C t := by
  have hi : ∫ ω, widthSq (F (q ω)) ∂P = ∫ x, widthSq (F x) ∂Q := by
    rw [← hq.map_eq]
    exact (integral_map (f := fun x => widthSq (F x)) hq.measurable.aemeasurable
      (width_meas.comp hF).aestronglyMeasurable).symm
  have h0 := var_pull hq (X := fun x => F x 0) ((measurable_pi_apply 0).comp hF)
  have h1 := var_pull hq (X := mean ∘ F) (mean_meas.comp hF)
  obtain ⟨a, b, d, e, f⟩ := h
  refine ⟨hq.integrable_comp_of_integrable a, b.comp_measurePreserving hq, d.comp_measurePreserving hq, ?_, ?_⟩
  · intro ht; have := e ht; rw [hi, h0]; change _ ∧ _ ∧ bounds c C (variance (fun ω => (mean ∘ F) (q ω)) P) _
    rw [h1]; exact this
  · intro ht; have := f ht; rw [hi, h0]; change _ ∧ _ ∧ bounds c C (variance (fun ω => (mean ∘ F) (q ω)) P) _
    rw [h1]; exact this

lemma limits_pull (hq : MeasurePreserving q P Q) {ι : Type} [Preorder ι] {F : ι → S' → Surface L}
    (hF : ∀ i, Measurable (F i)) {d : ι → ℝ} {r : ℝ} (h : limits Q F d r) :
    limits P (fun i ω => F i (q ω)) d r := by
  refine ⟨h.1.congr fun i => ?_, h.2.congr fun i => ?_⟩
  · rw [var_pull hq (X := fun x => F i x 0) ((measurable_pi_apply 0).comp (hF i))]
  · rw [← var_pull hq (X := mean ∘ F i) (mean_meas.comp (hF i))]; rfl

lemma height_meas (hL : 3 ≤ L) (α : unitInterval) (n : ℕ) :
    Measurable fun z : Stream L => height z n := by
  obtain ⟨-, had, A, -, h⟩ := modelAndClocks.{0} L hL
  have hl : IsProbabilityMeasure (letterLaw L (Cell.cellLaw α)) := by unfold letterLaw; infer_instance
  exact (((h (Cell.cellLaw α) (had α)).2 (Stream L) (streamLaw L (Cell.cellLaw α))).1 id
    ⟨measurable_id, iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
      fun k => ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩⟩ n).1

/-- Use the law of the stream for fixed counts and its joint law with the
count path for Poisson time. Only independence at each observation is used. -/
theorem exper (hL : 3 ≤ L) {α : unitInterval} {t₀ c C σ₂ : ℝ} (h : experiments.{0} L α t₀ c C σ₂) :
    experiments.{u} L α t₀ c C σ₂ := by
  have hH := height_meas hL α
  have iid : ∀ {S : Type u} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {S' : Type}
      [MeasurableSpace S'] {Q : Measure S'} [IsProbabilityMeasure Q] {q : S → S'} {Z : S' → Stream L},
      MeasurePreserving q P Q → Measurable Z → IID P (letterLaw L (Cell.cellLaw α)) (Z ∘ q) →
      IID Q (letterLaw L (Cell.cellLaw α)) Z := by
    intro S _ P _ S' _ Q _ q Z hq hZ hi
    have hk : ∀ k, Measurable fun x => Z x k := fun k => (measurable_pi_apply k).comp hZ
    have hm : ∀ k, Q.map (fun x => Z x k) = P.map (fun ω => (Z ∘ q) ω k) := fun k => by
      rw [← hq.map_eq, Measure.map_map (hk k) hq.measurable]; rfl
    refine ⟨hZ, (iIndepFun_iff_map_fun_eq_infinitePi_map hk).2 ?_, fun k => ⟨(hk k).aemeasurable, ?_⟩⟩
    · have := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => (hk k).comp hq.measurable)).1 hi.2.1
      simp only [hm]
      rw [← hq.map_eq, Measure.map_map (measurable_pi_iff.2 hk) hq.measurable]; exact this
    · rw [hm k]; exact (hi.2.2 k).map_eq
  intro S _ P _ Z hZ
  have q1 : MeasurePreserving Z P (P.map Z) := ⟨hZ.1, rfl⟩
  have p1 : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.1.aemeasurable).2 inferInstance
  obtain ⟨a, b, -⟩ := h (Stream L) (P.map Z) id (iid q1 measurable_id hZ)
  refine ⟨fun n hn => table_pull q1 (hH n) (a n hn), limits_pull q1 hH b, fun N hN => ?_⟩
  let q : S → Stream L × (Time → ℕ) := fun ω => (Z ω, fun t => N t ω)
  have mq : Measurable q := hZ.1.prodMk (measurable_pi_iff.2 fun t => (hN t).1)
  have q2 : MeasurePreserving q P (P.map q) := ⟨mq, rfl⟩
  have p2 : IsProbabilityMeasure (P.map q) := (Measure.isProbabilityMeasure_map_iff mq.aemeasurable).2 inferInstance
  obtain ⟨-, -, d⟩ := h _ (P.map q) Prod.fst (iid q2 measurable_fst hZ)
  have mt : ∀ t : Time, Measurable fun x : Stream L × (Time → ℕ) => x.2 t := fun t =>
    (measurable_pi_apply t).comp measurable_snd
  obtain ⟨e, f⟩ := d (fun t x => x.2 t) fun t => by
    refine ⟨mt t, ?_, ⟨(mt t).aemeasurable, ?_⟩⟩
    · refine (indepFun_iff_map_prod_eq_prod_map_map (mt t).aemeasurable measurable_fst.aemeasurable).2 ?_
      rw [Measure.map_map ((mt t).prodMk measurable_fst) mq, Measure.map_map (mt t) mq,
        Measure.map_map measurable_fst mq]
      exact (indepFun_iff_map_prod_eq_prod_map_map (hN t).1.aemeasurable hZ.1.aemeasurable).1 (hN t).2.1
    · rw [Measure.map_map (mt t) mq]; exact (hN t).2.2.map_eq
  have mF : ∀ t : Time, Measurable fun x : Stream L × (Time → ℕ) => height x.1 (x.2 t) := fun t =>
    (measurable_from_prod_countable_left hH : Measurable fun y : Stream L × ℕ => height y.1 y.2).comp
      (measurable_fst.prodMk (mt t))
  exact ⟨fun t ht => table_pull q2 (mF t) (e t ht), limits_pull q2 mF f⟩

end TetrominoDeposition.RcPowersTransfer

namespace TetrominoDeposition.Ring

open RcPowersTransfer

/-- T:rc-powers. The column and spatial mean share the variance rates of
order L^(-3/2) per launch and L^(-1/2) per unit of Poisson time. The transfer
keeps the same constants, matching time, stationary law and rates. -/
theorem rcPowers.{u} : RcPowers.{u} := by
  intro α hα
  obtain ⟨hin, L₀, t₀, c, C, h6, h1, h2, h3, h⟩ := rc_powers α hα
  refine ⟨inputs' hin, L₀, t₀, c, C, h6, h1, h2, h3, fun L _ hL => ?_⟩
  obtain ⟨a, T, σ₂, b, d, e, f, g, i, j, k⟩ := h L hL
  refine ⟨a, T, σ₂, b, d, e, fun S _ P _ N M hm => ?_, g, i, j, exper (by omega) k⟩
  obtain ⟨ρ, hρ, hc, -⟩ := Cell.Chord.build_model hm
  have := f _ ρ _ _ hc
  rw [Cell.Chord.velocity_model hm hc]; exact this

end TetrominoDeposition.Ring
