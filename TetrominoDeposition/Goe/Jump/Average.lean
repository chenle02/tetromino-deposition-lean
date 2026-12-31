/-
Le Chen. The reverse side: averaged over the uniform shift of the site, the probability that
the minimum of H - V is nearly reached on a cell is at most a constant times the length of the
cell. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Sweep
public import TetrominoDeposition.Goe.Jump.Motion
public import TetrominoDeposition.Goe.Jump.Couple
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

/-- The profile u, seen from the site c, has a rational site in the cell [p, q] where it is above
its values at all rational sites in [-m, m] outside the cell. -/
def caught (p q m : ℝ) : Set (ℝ × (ℝ → ℝ)) :=
  {z | ∃ ξ : ℚ, (ξ : ℝ) + z.1 ∈ Icc p q ∧
    ∀ η : ℚ, |(η : ℝ)| ≤ m → (η : ℝ) + z.1 ∉ Icc p q → z.2 η < z.2 ξ}

lemma caught_meas (p q m : ℝ) : MeasurableSet (caught p q m) := by
  have c (η : ℚ) : MeasurableSet {z : ℝ × (ℝ → ℝ) | (η : ℝ) + z.1 ∈ Icc p q} :=
    (measurable_const.add measurable_fst) measurableSet_Icc
  have v (η : ℚ) : Measurable fun z : ℝ × (ℝ → ℝ) => z.2 η :=
    (measurable_pi_apply _).comp measurable_snd
  have e : caught p q m = ⋃ ξ : ℚ, ({z | (ξ : ℝ) + z.1 ∈ Icc p q} ∩ ⋂ η : ℚ,
      ({z | (η : ℝ) + z.1 ∈ Icc p q} ∪ {z | |(η : ℝ)| ≤ m → z.2 η < z.2 ξ})) := by
    ext z
    simp only [caught, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union]
    refine exists_congr fun ξ => and_congr_right fun _ => forall_congr' fun η => ?_
    tauto
  rw [e]
  refine .iUnion fun ξ => (c ξ).inter (.iInter fun η => (c η).union ?_)
  by_cases h : |(η : ℝ)| ≤ m
  · simp only [h, true_imp_iff]
    exact measurableSet_lt (v η) (v ξ)
  · simp [h]

/-- For one profile the sites c that catch the cell fill a set of small measure. -/
lemma caught_volume {p q m a : ℝ} (in_box : ∀ v ∈ Icc p q, |v - a| ≤ m - 1)
    (u : ℝ → ℝ) :
    volume {δ : ℝ | δ ∈ Icc (0 : ℝ) 1 ∧ (a + δ, u) ∈ caught p q m} ≤ ENNReal.ofReal (q - p) := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun δ hδ δ' hδ' => ?_)
  obtain ⟨h1, ξ, hξ, H⟩ := hδ
  obtain ⟨h1', ξ', hξ', H'⟩ := hδ'
  simp only at hξ hξ' H H'
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have box {δ : ℝ} (hd : δ ∈ Icc (0 : ℝ) 1) {ξ : ℚ} (h : (ξ : ℝ) + (a + δ) ∈ Icc p q) :
      |(ξ : ℝ)| ≤ m := by
    have := abs_le.1 (in_box _ h)
    rw [abs_le]
    constructor <;> linarith [hd.1, hd.2, this.1, this.2]
  by_cases h2 : (ξ' : ℝ) + (a + δ) ∈ Icc p q
  · rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, hξ'.1, hξ'.2]
  · by_cases h3 : (ξ : ℝ) + (a + δ') ∈ Icc p q
    · rw [abs_le]
      constructor <;> linarith [h3.1, h3.2, hξ.1, hξ.2]
    · have := H ξ' (box h1' hξ') h2
      have := H' ξ (box h1 hξ) h3
      linarith

/-- A continuous path for which the site x wins is caught. -/
lemma wins_caught {p q m c x Δ : ℝ} (hΔ : 0 < Δ) (hx : x ∈ Icc p q) {G V : ℝ → ℝ}
    (hG : Continuous G) (hV : Continuous V)
    (h : G ∈ wins {y | ∃ η : ℚ, |(η : ℝ)| ≤ m ∧ y = η + c} V Δ p q x) :
    (c, fun η => V (η + c) + G (η + c)) ∈ caught (p - Δ ^ 2) (q + Δ ^ 2) m := by
  have d0 : 0 < Δ ^ 2 := by positivity
  have cs : Continuous fun y : ℝ => y + c := by fun_prop
  have cu : Continuous fun y : ℝ => V (y + c) + G (y + c) := (hV.comp cs).add (hG.comp cs)
  have o : IsOpen ({y : ℝ | G x + V x - Δ < V (y + c) + G (y + c)} ∩
      (fun y => y + c) ⁻¹' Ioo (p - Δ ^ 2) (q + Δ ^ 2)) :=
    (isOpen_lt continuous_const cu).inter (isOpen_Ioo.preimage cs)
  obtain ⟨ξ, h1, h2⟩ := Rat.denseRange_cast.exists_mem_open o ⟨x - c, by
    simp only [sub_add_cancel, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨by linarith, by linarith [hx.1], by linarith [hx.2]⟩⟩
  refine ⟨ξ, Ioo_subset_Icc_self h2, fun η hη hn => ?_⟩
  have := h _ ⟨η, hη, rfl⟩ hn
  have h3 : G x + V x - Δ < V (ξ + c) + G (ξ + c) := h1
  change V (η + c) + G (η + c) < V (ξ + c) + G (ξ + c)
  linarith

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {k : Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The profile of the reverse test, seen from the site c. -/
def seen (k : Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ) (c : ℝ) (p : Ω × S) (η : ℝ) : ℝ :=
  k p.1 c (η + c) - B p.2 (η + c)

omit [IsProbabilityMeasure P] in
/-- The law of the profile seen from c does not depend on c, up to a constant. -/
lemma seen_caught (hB : TwoSidedMotion Q B) (mk : Measurable k)
    (tr : ∀ b, IdentDistrib (fun ω x y => k ω (x + b) (y + b)) k P P) (p q m c c' : ℝ) :
    (P.prod Q) {z | (c', seen k B c z) ∈ caught p q m} =
      (P.prod Q) {z | (c', seen k B 0 z) ∈ caught p q m} := by
  have mc : MeasurableSet {u : ℝ → ℝ | (c', u) ∈ caught p q m} :=
    (measurable_const.prodMk measurable_id) (caught_meas p q m)
  let F : (ℝ → ℝ → ℝ) × (ℝ → ℝ) → ℝ → ℝ := fun w η => w.1 0 η - w.2 η
  have mF : Measurable F := measurable_pi_iff.2 fun η => by
    have e : Measurable fun w : (ℝ → ℝ → ℝ) × (ℝ → ℝ) => w.1 0 η :=
      (measurable_pi_apply η).comp ((measurable_pi_apply (0 : ℝ)).comp measurable_fst)
    exact e.sub ((measurable_pi_apply η).comp measurable_snd)
  have l1 := tr c
  have l2 : IdentDistrib (fun σ x => B σ (x + c) - B σ c) B Q Q :=
    motion_unique (motion_shift hB c) hB
  have m2 := (motion_shift hB c).measurable
  have m1 : Measurable fun ω x y => k ω (x + c) (y + c) :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp mk)
  have joint : IdentDistrib
      (fun z : Ω × S => ((fun x y => k z.1 (x + c) (y + c)), fun x => B z.2 (x + c) - B z.2 c))
      (fun z => (k z.1, B z.2)) (P.prod Q) (P.prod Q) := by
    refine ⟨((m1.comp measurable_fst).prodMk (m2.comp measurable_snd)).aemeasurable,
      ((mk.comp measurable_fst).prodMk (hB.measurable.comp measurable_snd)).aemeasurable, ?_⟩
    have e1 := Measure.map_prod_map P Q m1 m2
    have e2 := Measure.map_prod_map P Q mk hB.measurable
    rw [l1.map_eq, l2.map_eq] at e1
    exact e1.symm.trans e2
  have := (joint.comp mF).measure_mem_eq mc
  have e : {z | (c', seen k B c z) ∈ caught p q m} = (F ∘ fun z : Ω × S =>
      ((fun x y => k z.1 (x + c) (y + c)), fun x => B z.2 (x + c) - B z.2 c)) ⁻¹'
        {u | (c', u) ∈ caught p q m} := by
    ext z
    simp only [caught, mem_ofPred_eq, mem_preimage, comp_apply, F, seen, zero_add]
    refine exists_congr fun ξ => and_congr_right fun _ => forall_congr' fun η =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith
  have z0 (z : Ω × S) : seen k B 0 z = F (k z.1, B z.2) := by
    ext η
    simp only [seen, F, add_zero]
  rw [e, this]
  simp only [z0]
  rfl

/-- **The average over the shift.** -/
theorem average (hB : TwoSidedMotion Q B) (mk : Measurable k)
    (ck : ∀ ω, Continuous (uncurry (k ω)))
    (tr : ∀ b, IdentDistrib (fun ω x y => k ω (x + b) (y + b)) k P P) {a p q m Δ L : ℝ}
    {E : Set ℝ} (hpq : p ≤ q) (hΔ : 0 < Δ) (hL : 0 < L)
    (in_box : ∀ v ∈ Icc (p - Δ ^ 2) (q + Δ ^ 2), |v - a| ≤ m - 1)
    (box_in : ∀ v, |v - a| ≤ m + 1 → v ∈ E) (N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ β : ℝ × Ω → ℝ, Measurable β ∧ (∀ z, 0 ≤ β z ∧
        β z ≤ L + Real.exp (N * (N + 1) / 2 * 128) / L ^ N) ∧
      (∀ δ ∈ Icc (0 : ℝ) 1, ∀ ω, ∀ x ∈ Icc p q,
        Q.real {σ | (fun y => -B σ y) ∈ near E (k ω (a + δ)) Δ x} ≤ β (δ, ω)) ∧
      ∫ z, β z ∂(((j : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / j))).prod P) ≤
        L * (j * (q - p + 2 * Δ ^ 2)) + Real.exp (N * (N + 1) / 2 * 128) / L ^ N := by
  set err := Real.exp (N * (N + 1) / 2 * 128) / L ^ N with herr
  have err0 : 0 ≤ err := by positivity
  set p' := p - Δ ^ 2
  set q' := q + Δ ^ 2
  have d0 : 0 < Δ ^ 2 := by positivity
  have hpq' : p' ≤ q' := by simp only [p', q']; linarith
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  let T : (ℝ × Ω) × S → ℝ × (ℝ → ℝ) := fun z => (a + z.1.1, seen k B (a + z.1.1) (z.1.2, z.2))
  have mT : Measurable T := by
    refine (measurable_const.add (measurable_fst.comp measurable_fst)).prodMk
      (measurable_pi_iff.2 fun η => ?_)
    have u1 := measurable_uncurry_of_continuous_of_measurable
      (u := fun (δ : ℝ) (z : Ω × S) => seen k B (a + δ) z η)
      (fun z => ((ck z.1).comp (by fun_prop : Continuous fun δ : ℝ =>
        ((a + δ, η + (a + δ)) : ℝ × ℝ))).sub ((hB.continuous z.2).comp (by fun_prop)))
      fun δ => (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp mk)).comp
        measurable_fst).sub ((value_measurable hB _).comp measurable_snd)
    exact u1.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let D : Set ((ℝ × Ω) × S) := T ⁻¹' caught p' q' m
  have mD : MeasurableSet D := mT (caught_meas _ _ _)
  let β : ℝ × Ω → ℝ := fun z => L * Q.real (Prod.mk z ⁻¹' D) + err
  have mβ' : Measurable fun z => Q (Prod.mk z ⁻¹' D) := measurable_measure_prodMk_left mD
  have mβ : Measurable β := (mβ'.ennreal_toReal.const_mul L).add_const _
  have q1 (z : ℝ × Ω) : Q.real (Prod.mk z ⁻¹' D) ≤ 1 := measureReal_le_one
  refine ⟨β, mβ, fun z => ⟨by positivity, ?_⟩, fun δ hδ ω x hx => ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (q1 z) hL.le
    simp only [β]
    linarith
  · let Y : Set ℝ := {y | ∃ η : ℚ, |(η : ℝ)| ≤ m ∧ y = η + (a + δ)}
    have hY : Y.Countable := by
      refine (countable_range fun η : ℚ => (η : ℝ) + (a + δ)).mono ?_
      rintro y ⟨η, -, rfl⟩
      exact ⟨η, rfl⟩
    have sub : Y ⊆ E := by
      rintro y ⟨η, h, rfl⟩
      refine box_in _ ?_
      have := abs_le.1 h
      rw [abs_le]
      constructor <;> linarith [hδ.1, hδ.2, this.1, this.2]
    refine (near_wins (motion_neg hB) hY sub (U := k ω (a + δ)) hΔ hx hL N).trans ?_
    have s : {σ | (fun y => -B σ y) ∈ wins Y (k ω (a + δ)) Δ p q x} ⊆ Prod.mk (δ, ω) ⁻¹' D := by
      intro σ h
      have := wins_caught hΔ hx (hB.continuous σ).neg
        ((ck ω).comp (by fun_prop : Continuous fun y : ℝ => ((a + δ, y) : ℝ × ℝ))) h
      change (a + δ, seen k B (a + δ) (ω, σ)) ∈ caught p' q' m
      convert this using 2
      ext η
      simp only [seen, comp_apply, uncurry, Pi.neg_apply]
      ring
    have := mul_le_mul_of_nonneg_left (measureReal_mono (μ := Q) s) hL.le
    simp only [β]
    linarith
  · set ν : Measure ℝ := (j : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / j)) with hν
    have pν : IsProbabilityMeasure ν := ⟨by
      rw [hν, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        smul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul j0.le,
        mul_one_div_cancel j0.ne', ENNReal.ofReal_one]⟩
    have iq : Integrable (fun z => Q.real (Prod.mk z ⁻¹' D)) (ν.prod P) :=
      (integrable_const (1 : ℝ)).mono' mβ'.ennreal_toReal.aestronglyMeasurable
        (.of_forall fun z => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact q1 z)
    have key : ((ν.prod P).prod Q) D ≤ ENNReal.ofReal (j * (q' - p')) := by
      let D' : Set (ℝ × (Ω × S)) := {z | (a + z.1, seen k B 0 z.2) ∈ caught p' q' m}
      have mD' : MeasurableSet D' := by
        refine ((measurable_const.add measurable_fst).prodMk (measurable_pi_iff.2 fun η => ?_))
          (caught_meas p' q' m)
        exact ((((measurable_pi_apply _).comp ((measurable_pi_apply _).comp mk)).comp
          measurable_fst).sub ((value_measurable hB _).comp measurable_snd)).comp measurable_snd
      have e1 : ((ν.prod P).prod Q) D = (ν.prod (P.prod Q)) D' := by
        have ms := (measurePreserving_prodAssoc ν P Q).symm
        have mD2 : MeasurableSet (MeasurableEquiv.prodAssoc.symm ⁻¹' D :
          Set (ℝ × (Ω × S))) := MeasurableEquiv.prodAssoc.symm.measurable mD
        rw [← ms.measure_preimage mD.nullMeasurableSet, Measure.prod_apply mD2,
          Measure.prod_apply mD']
        exact lintegral_congr fun δ => seen_caught hB mk tr p' q' m (a + δ) (a + δ)
      rw [e1, Measure.prod_apply_symm mD']
      refine (lintegral_mono fun z => ?_).trans (by simp : ∫⁻ _ : Ω × S,
        ENNReal.ofReal (j * (q' - p')) ∂(P.prod Q) ≤ _)
      have ms : MeasurableSet ((fun δ => (δ, z)) ⁻¹' D') := measurable_prodMk_right mD'
      rw [hν, smul_apply, Measure.restrict_apply ms, smul_eq_mul, ENNReal.ofReal_mul j0.le,
        ENNReal.ofReal_natCast]
      gcongr
      refine (measure_mono fun δ h => ?_).trans (caught_volume in_box (seen k B 0 z))
      have h1 : (1 : ℝ) / j ≤ 1 := by
        rw [div_le_one j0]
        exact_mod_cast hj
      exact ⟨⟨h.2.1, h.2.2.trans h1⟩, h.1⟩
    have e2 : ∫ z, Q.real (Prod.mk z ⁻¹' D) ∂(ν.prod P) ≤ j * (q' - p') := by
      have : ∫ z, Q.real (Prod.mk z ⁻¹' D) ∂(ν.prod P) = ((ν.prod P).prod Q).real D := by
        rw [measureReal_def, Measure.prod_apply mD]
        exact integral_toReal mβ'.aemeasurable (.of_forall fun z => measure_lt_top _ _)
      rw [this, measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal ?_ key
      have : 0 ≤ q' - p' := by linarith
      positivity
    simp only [β]
    rw [integral_add (iq.const_mul L) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have : q' - p' = q - p + 2 * Δ ^ 2 := by simp only [p', q']; ring
    rw [← this]
    gcongr

end TetrominoDeposition.Goe.Jump
