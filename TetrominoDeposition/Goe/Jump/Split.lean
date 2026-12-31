/-
Le Chen. The input on [a,z], its increment on [z,b-l] and the field on [b,e] are independent.
So the probability of an event of the pair of profiles is an average, over the input on [a,z],
of the probabilities for the field moved by an independent normal variable. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Right
public import TetrominoDeposition.Goe.Jump.Invert

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma map_prob {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

/-- X is independent of Y and of the kernel. -/
theorem split_law {α β κ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace κ]
    {X : S → α} {Y : S → β} {k : Ω → κ} (mX : Measurable X) (mY : Measurable Y)
    (mk : Measurable k) (h : IndepFun X Y Q) :
    (Q.map X).prod ((P.prod Q).map fun p => (k p.1, Y p.2)) =
      (P.prod Q).map fun p => (X p.2, (k p.1, Y p.2)) := by
  have m2 : Measurable fun p : Ω × S => (k p.1, Y p.2) :=
    (mk.comp measurable_fst).prodMk (mY.comp measurable_snd)
  have m1 : Measurable fun p : Ω × S => (X p.2, (k p.1, Y p.2)) :=
    (mX.comp measurable_snd).prodMk m2
  have : IsProbabilityMeasure (Q.map X) := map_prob mX.aemeasurable
  have : IsProbabilityMeasure ((P.prod Q).map fun p => (k p.1, Y p.2)) :=
    map_prob m2.aemeasurable
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply m1 (hs.prod ht), Measure.map_apply mX hs, Measure.map_apply m2 ht,
    Measure.prod_apply (m1 (hs.prod ht)), Measure.prod_apply (m2 ht), ← lintegral_const_mul _
      (measurable_measure_prodMk_left (m2 ht))]
  refine lintegral_congr fun ω => ?_
  exact (h.measure_inter_preimage_eq_mul s {y | (k ω, y) ∈ t} hs
    (measurable_const.prodMk measurable_id ht))

/-- The law of the field. -/
def prof (P : Measure Ω) (Q : Measure S) (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ) (t b e : ℝ) :
    Measure (Icc b e → ℝ) :=
  (P.prod Q).map fun p => fld t b e (K (t ^ 120) p.1, B p.2)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma field_meas (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {t : ℝ} (ht : t ∈ Small)
    (b e : ℝ) : Measurable fun p : Ω × S => fld t b e (K (t ^ 120) p.1, B p.2) :=
  (fld_meas t b e).comp (((kernel_meas ev ht).comp measurable_fst).prodMk
    (hB.measurable.comp measurable_snd))

lemma prof_prob (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {t : ℝ} (ht : t ∈ Small)
    (b e : ℝ) : IsProbabilityMeasure (prof P Q K B t b e) :=
  map_prob (field_meas hB ev ht b e).aemeasurable

/-- The right profile relative to the input at z. -/
def shifted (t z b e : ℝ) (q : Pt) : Icc b e → ℝ := fun y =>
  (q.2 (b - half t) - q.2 z) + fld t b e q y

lemma shifted_meas (t z b e : ℝ) : Measurable (shifted t z b e) :=
  measurable_pi_iff.2 fun y => ((value_meas _).sub (value_meas _)).add
    ((measurable_pi_apply y).comp (fld_meas t b e))

omit [IsProbabilityMeasure Q] in
lemma cut_meas (hB : TwoSidedMotion Q B) (u v : ℝ) : Measurable fun σ => cut u v (B σ) :=
  measurable_pi_iff.2 fun _ => (value_measurable hB _).sub (value_measurable hB _)

/-- Events of the shifted field. -/
theorem shifted_event (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {t : ℝ}
    (ht : t ∈ Small) {z b e : ℝ} (hz : z ≤ b - half t) (hbe : b ≤ e) {E : Set (Icc b e → ℝ)}
    (mE : MeasurableSet E) :
    (P.prod Q).real {p | shifted t z b e (K (t ^ 120) p.1, B p.2) ∈ E} =
      moved (b - half t - z) (prof P Q K B t b e) E := by
  have h := half_pos ht
  have mK := kernel_meas ev ht
  have ind := (cut_independent hB (u := ![z, b - half t]) (v := ![b - half t, e + half t])
    (by
      intro i
      fin_cases i
      · exact hz
      · change b - half t ≤ e + half t
        linarith) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)).indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have ind1 : IndepFun (fun σ => B σ (b - half t) - B σ z)
      (fun σ => cut (b - half t) (e + half t) (B σ)) Q := by
    have mφ : Measurable fun H : ℝ → ℝ => H (b - half t) := measurable_pi_apply _
    have := ind.comp (φ := fun H : ℝ → ℝ => H (b - half t)) (ψ := id) mφ
      measurable_id
    have c (σ : S) : cut z (b - half t) (B σ) (b - half t) = B σ (b - half t) - B σ z :=
      cut_on _ (right_mem_Icc.2 hz)
    simpa only [comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, c, id] using this
  have mG : Measurable fun σ => B σ (b - half t) - B σ z :=
    (value_measurable hB _).sub (value_measurable hB _)
  have mc := cut_meas hB (b - half t) (e + half t)
  have law := split_law (P := P) mG mc mK ind1
  have G : Q.map (fun σ => B σ (b - half t) - B σ z) =
      gaussianReal 0 (2 * (b - half t - z).toNNReal) := by
    have := (increment_law hB z (b - half t)).map_eq
    rwa [abs_of_nonneg (sub_nonneg.2 hz)] at this
  have m2 : Measurable fun p : Ω × S =>
      ((K (t ^ 120) p.1, cut (b - half t) (e + half t) (B p.2)) : Pt) :=
    (mK.comp measurable_fst).prodMk (mc.comp measurable_snd)
  have pe : prof P Q K B t b e = ((P.prod Q).map fun p : Ω × S =>
      ((K (t ^ 120) p.1, cut (b - half t) (e + half t) (B p.2)) : Pt)).map (fld t b e) := by
    rw [Measure.map_map (fld_meas t b e) m2, prof]
    congr 1
    ext p : 1
    exact fld_local ht hbe _ _ (kernel_cont ev ht p.1) (hB.continuous p.2)
  have : IsProbabilityMeasure ((P.prod Q).map fun p : Ω × S =>
      ((K (t ^ 120) p.1, cut (b - half t) (e + half t) (B p.2)) : Pt)) :=
    map_prob m2.aemeasurable
  have mA : Measurable fun q : ℝ × (Icc b e → ℝ) => fun j => q.1 + q.2 j :=
    measurable_pi_iff.2 fun j =>
      measurable_fst.add ((measurable_pi_apply j).comp measurable_snd)
  have prodmap := Measure.map_prod_map (gaussianReal 0 (2 * (b - half t - z).toNNReal))
    ((P.prod Q).map fun p : Ω × S =>
      ((K (t ^ 120) p.1, cut (b - half t) (e + half t) (B p.2)) : Pt)) measurable_id
    (fld_meas t b e)
  rw [Measure.map_id, ← pe, ← G, law] at prodmap
  have m3 : Measurable fun p : Ω × S => (B p.2 (b - half t) - B p.2 z,
      ((K (t ^ 120) p.1, cut (b - half t) (e + half t) (B p.2)) : Pt)) :=
    (mG.comp measurable_snd).prodMk m2
  have mE2 : MeasurableSet {q : ℝ × (Icc b e → ℝ) | (fun j => q.1 + q.2 j) ∈ E} := mA mE
  rw [moved, ← G, prodmap, Measure.map_map (measurable_id.prodMap (fld_meas t b e)) m3,
    map_measureReal_apply ((measurable_id.prodMap (fld_meas t b e)).comp m3) mE2]
  congr 1
  ext p
  have l := fld_local ht hbe _ _ (kernel_cont ev ht p.1) (hB.continuous p.2)
  simp only [mem_preimage, comp_apply, Prod.map, id]
  change shifted t z b e (K (t ^ 120) p.1, B p.2) ∈ E ↔
    (fun j => (B p.2 (b - half t) - B p.2 z) +
      fld t b e (K (t ^ 120) p.1, cut (b - half t) (e + half t) (B p.2)) j) ∈ E
  rw [← l]
  rfl

/-- The input on [a,z] relative to z. -/
def leftPart (a z : ℝ) (H : ℝ → ℝ) : Icc a z → ℝ := fun x => H x - H z

omit [IsProbabilityMeasure Q] in
lemma leftPart_meas (hB : TwoSidedMotion Q B) (a z : ℝ) : Measurable fun σ => leftPart a z (B σ) :=
  measurable_pi_iff.2 fun _ => (value_measurable hB _).sub (value_measurable hB _)

/-- Events of the pair of profiles. -/
theorem pair_event (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {t : ℝ}
    (ht : t ∈ Small) {a z b e : ℝ} (ha : a ≤ z) (hz : z ≤ b - half t) (hbe : b ≤ e)
    {E : Set ((Icc a z → ℝ) × (Icc b e → ℝ))} (mE : MeasurableSet E) :
    Integrable (fun w => moved (b - half t - z) (prof P Q K B t b e) {f | (w, f) ∈ E})
      (Q.map fun σ => leftPart a z (B σ)) ∧
    (P.prod Q).real {p | (leftPart a z (B p.2), shifted t z b e (K (t ^ 120) p.1, B p.2)) ∈ E} =
      ∫ w, moved (b - half t - z) (prof P Q K B t b e) {f | (w, f) ∈ E}
        ∂Q.map fun σ => leftPart a z (B σ) := by
  have h := half_pos ht
  have mK := kernel_meas ev ht
  have ind := (cut_independent hB (u := ![a, z]) (v := ![z, e + half t])
    (by
      intro i
      fin_cases i
      · exact ha
      · change z ≤ e + half t
        linarith) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)).indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have mr : Measurable fun (H : ℝ → ℝ) => leftPart a z H :=
    measurable_pi_iff.2 fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have ind1 : IndepFun (fun σ => leftPart a z (B σ)) (fun σ => cut z (e + half t) (B σ)) Q := by
    have := ind.comp (φ := leftPart a z) (ψ := id) mr measurable_id
    have c (σ : S) : leftPart a z (cut a z (B σ)) = leftPart a z (B σ) := by
      ext x
      simp only [leftPart, cut_on _ x.2, cut_on _ (right_mem_Icc.2 ha), sub_sub_sub_cancel_right]
    simpa only [comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, c, id] using this
  have mL := leftPart_meas hB a z
  have mc := cut_meas hB z (e + half t)
  have law := split_law (P := P) mL mc mK ind1
  have m2 : Measurable fun p : Ω × S => ((K (t ^ 120) p.1, cut z (e + half t) (B p.2)) : Pt) :=
    (mK.comp measurable_fst).prodMk (mc.comp measurable_snd)
  have sh (p : Ω × S) : shifted t z b e (K (t ^ 120) p.1, cut z (e + half t) (B p.2)) =
      shifted t z b e (K (t ^ 120) p.1, B p.2) := by
    have l : Local z (e + half t) (shifted t z b e) := fun k H hk hH => by
      ext y
      have y1 := y.2.1
      have y2 := y.2.2
      have m1 : (y : ℝ) ∈ Icc (b - half t) (e + half t) := ⟨by linarith, by linarith⟩
      have c := current_local (by linarith) m1 hz le_rfl k H hk hH
      have i := increment_local (u := z) (v := e + half t) (x := z) (y := y)
        ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ k H hk hH
      simp only [current, shifted, fld] at c i ⊢
      linarith
    exact (l _ _ (kernel_cont ev ht p.1) (hB.continuous p.2)).symm
  set μL := Q.map fun σ => leftPart a z (B σ)
  set μR := (P.prod Q).map fun p : Ω × S => ((K (t ^ 120) p.1, cut z (e + half t) (B p.2)) : Pt)
  have : IsProbabilityMeasure μL := map_prob mL.aemeasurable
  have : IsProbabilityMeasure μR := map_prob m2.aemeasurable
  have mφ : Measurable fun q : (Icc a z → ℝ) × Pt => (q.1, shifted t z b e q.2) :=
    measurable_fst.prodMk ((shifted_meas t z b e).comp measurable_snd)
  have mE' : MeasurableSet {q : (Icc a z → ℝ) × Pt | (q.1, shifted t z b e q.2) ∈ E} := mφ mE
  have e1 (w : Icc a z → ℝ) : μR.real {q | (w, shifted t z b e q) ∈ E} =
      moved (b - half t - z) (prof P Q K B t b e) {f | (w, f) ∈ E} := by
    have mw : MeasurableSet {f | (w, f) ∈ E} := (measurable_const.prodMk measurable_id) mE
    have mw' : MeasurableSet {q : Pt | (w, shifted t z b e q) ∈ E} := shifted_meas t z b e mw
    rw [← shifted_event hB ev ht hz hbe mw, map_measureReal_apply m2 mw']
    congr 1
    ext p
    simp only [mem_preimage]
    change (w, shifted t z b e (K (t ^ 120) p.1, cut z (e + half t) (B p.2))) ∈ E ↔ _
    rw [sh]
    rfl
  have mm := measurable_measure_prodMk_left (ν := μR) mE'
  have i1 : Integrable (fun w => μR.real {q | (w, shifted t z b e q) ∈ E}) μL :=
    (integrable_const (1 : ℝ)).mono' mm.ennreal_toReal.aestronglyMeasurable
      (.of_forall fun w => by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  simp only [e1] at i1
  refine ⟨i1, ?_⟩
  have m1 : Measurable fun p : Ω × S => (leftPart a z (B p.2),
      ((K (t ^ 120) p.1, cut z (e + half t) (B p.2)) : Pt)) :=
    (mL.comp measurable_snd).prodMk m2
  have e2 : (P.prod Q).real {p | (leftPart a z (B p.2),
      shifted t z b e (K (t ^ 120) p.1, B p.2)) ∈ E} =
      (μL.prod μR).real {q | (q.1, shifted t z b e q.2) ∈ E} := by
    rw [law, map_measureReal_apply m1 mE']
    congr 1
    ext p
    change _ ↔ (leftPart a z (B p.2),
      shifted t z b e (K (t ^ 120) p.1, cut z (e + half t) (B p.2))) ∈ E
    rw [sh]
    rfl
  rw [e2, measureReal_def, Measure.prod_apply mE',
    ← integral_toReal mm.aemeasurable (.of_forall fun _ => measure_lt_top _ _)]
  exact integral_congr_ae (.of_forall e1)

end TetrominoDeposition.Goe.Jump
