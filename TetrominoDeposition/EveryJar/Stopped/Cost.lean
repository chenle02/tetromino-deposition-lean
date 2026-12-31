/-
Le Chen. T:line-variance (c), E:jar-rate. One fair bit flip pairs kept with rejected
eligible candidates. So the expected count is twice the rejected part, at most 12T in every
box. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Stopped.Bill
public import TetrominoDeposition.EveryJar.Stopped.Read

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention Ancestry

variable {X : JarHistory} {T : Time} {J : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

def jarCharge (T : Time) (X : JarHistory) (z : Slot) (e : Bool) (x : TrialField) : ℝ≥0∞ :=
  if jarSlot T X (keepMask x) z = true ∧ keepMask x z = e then 1 else 0

lemma jarCharge_meas (h : chronology Λ 0 T X.1 J) (hX : good X.1) (hz : z ∈ J) (e : Bool) :
    Measurable (jarCharge T X z e) := by
  have hm : Measurable fun x => jarSlot T X (keepMask x) z := by
    simp_rw [← jarReadSlot_eq h hX hz]
    exact (jarReadSlot_meas T z).comp (measurable_const.prodMk keep_meas)
  exact Measurable.ite ((measurableSet_eq_fun hm measurable_const).inter
    (measurableSet_eq_fun keep_meas.eval measurable_const)) measurable_const measurable_const

lemma jarCharge_eq (h : chronology Λ 0 T X.1 J) (hX : good X.1) (hz : z ∈ J)
    (δ : unitInterval) :
    (∫⁻ x, jarCharge T X z true x ∂fieldLaw δ) = ∫⁻ x, jarCharge T X z false x ∂fieldLaw δ := by
  rw [← (flipKeep_law δ z).lintegral_comp (jarCharge_meas h hX hz true)]
  refine lintegral_congr fun x => ?_
  have ht : jarSlot T X (keepMask (flipKeep z x)) z = jarSlot T X (keepMask x) z :=
    jarTest_past hX (h.flip_before hX hz x) z.1
  simp only [jarCharge, ht]
  cases hx : (x z).1 <;> simp [keepMask, flipKeep, hx]

lemma jarCount_double (h : chronology Λ 0 T X.1 J) (hX : good X.1) (δ : unitInterval) :
    (∫⁻ x, (jarEligibleCount T X J x : ℝ≥0∞) ∂fieldLaw δ) =
      2 * ∫⁻ x, ∑ z ∈ J.toFinset, jarCharge T X z false x ∂fieldLaw δ := by
  have he (x : TrialField) : (jarEligibleCount T X J x : ℝ≥0∞) =
      ∑ z ∈ J.toFinset, jarCharge T X z true x + ∑ z ∈ J.toFinset, jarCharge T X z false x := by
    let F := jarSlot T X (keepMask x)
    have hc : (J.toFinset.filter fun z => F z).card = (J.filter F).length := by
      rw [← List.toFinset_filter]
      exact List.toFinset_card_of_nodup (h.distinct.filter _)
    change ((J.filter F).length : ℝ≥0∞) = _
    rw [← hc, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _z ∈ J.toFinset.filter (fun z => F z), (1 : ℝ≥0∞) := by simp
      _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        cases hx : keepMask x z <;> simp [F, jarCharge, hx]
  have hm (e : Bool) (z) (hz : z ∈ J.toFinset) :=
    jarCharge_meas h hX (List.mem_toFinset.mp hz) e
  simp_rw [he]
  rw [lintegral_add_left (Finset.measurable_fun_sum _ (hm true)),
    lintegral_finsetSum _ (hm true), lintegral_finsetSum _ (hm false),
    Finset.sum_congr rfl fun z hz => jarCharge_eq h hX (List.mem_toFinset.mp hz) δ, two_mul]

/-- Each rejected eligible candidate has its own entry in the bill, of size at least one. -/
lemma jarCharge_bill (h : chronology Λ 0 T X.1 J) (hX : good X.1) (x : TrialField) :
    (∑ z ∈ J.toFinset, jarCharge T X z false x) ≤ jarBill T (jarProposal X x).1 := by
  let K := keepMask x
  let F := J.toFinset.filter fun z => jarSlot T X K z = true ∧ K z = false
  let f := discardIndex T X.1 K
  let g := fun z : Slot =>
    jarEntry T z.1 z.2 (jarMasked X K true, (jarMasked X K false).1 z.1)
  have hf (z) (hz : z ∈ F) := Finset.mem_filter.mp hz
  have hi : InjOn f (F : Set Slot) := h.discard_inj hX fun z hz =>
    ⟨List.mem_toFinset.mp (hf z hz).1, (hf z hz).2.2⟩
  calc
    _ = ∑ _z ∈ F, (1 : ℝ≥0∞) := by unfold F; rw [Finset.sum_filter]; rfl
    _ ≤ ∑ z ∈ F, g (f z) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨ha, hb, hc⟩ := hf z hz
      have hz := List.mem_toFinset.mp ha
      obtain ⟨hm, ht⟩ := h.discard_time hX hz hc
      let m := portion false X.1 K
      change 1 ≤ if (f z).2 ∈ Finset.Ico (m z.1 0) (m z.1 T) then
        jarNear T (jarMasked X K true) (stamp m T (f z)) z.1 else 0
      rw [ite_eq_left hm, ht]
      exact jarEligible_near (jarMasked_good hX K true) (h.time hX hz).1.2 hb
    _ = ∑ y ∈ F.image f, g y := (Finset.sum_image hi).symm
    _ ≤ ∑' y, g y := sum_le_tsum _

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}

/-- The kept and rejected histories are two independent copies of the ordinary one. -/
lemma jarPair_law (h : Inputs μ P N B) (δ : unitInterval) :
    IdentDistrib (fun p : Ω × TrialField => (jarProposal (N p.1, B p.1) p.2).1)
      (fun z : Ω × Ω => ((N z.1, B z.1), (N z.2, B z.2))) (P.prod (fieldLaw δ)) (P.prod P) := by
  let X := fun ω => (N ω, B ω)
  have mX : Measurable X := h.1.1.prodMk h.2.1
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (coinLaw δ) := by unfold coinLaw; infer_instance
  have mp : MeasurePreserving X P (P.map X) := ⟨mX, rfl⟩
  have hd := measurePreserving_fst.comp (jarProposalLaw μ δ Ω P N B h)
  exact ⟨hd.measurable.aemeasurable, (mp.prod mp).measurable.aemeasurable,
    hd.map_eq.trans (mp.prod mp).map_eq.symm⟩

lemma jarKept_law (h : Inputs μ P N B) (δ : unitInterval) :
    IdentDistrib (fun p : Ω × TrialField => jarMasked (N p.1, B p.1) (keepMask p.2) true)
      (fun ω => (N ω, B ω)) (P.prod (fieldLaw δ)) P := by
  have mX : Measurable fun ω => (N ω, B ω) := h.1.1.prodMk h.2.1
  have he : IdentDistrib (fun z : Ω × Ω => (N z.1, B z.1)) (fun ω => (N ω, B ω)) (P.prod P) P := by
    refine ⟨(mX.comp measurable_fst).aemeasurable, mX.aemeasurable, ?_⟩
    rw [← measurePreserving_fst (μ := P) (ν := P) |>.map_eq, Measure.map_map mX measurable_fst,
      measurePreserving_fst.map_eq]
    rfl
  exact ((jarPair_law h δ).comp measurable_fst).trans he

lemma jarCost_upper (h : Inputs μ P N B) (Λ : Finset ℤ) (δ : unitInterval) (T : Time) :
    (∫⁻ p : Ω × TrialField,
      (jarEligibleCount T (N p.1, B p.1) (readBox Λ 0 T (N p.1)) p.2 : ℝ≥0∞) ∂P.prod (fieldLaw δ)) ≤
      12 * (T : ℝ≥0∞) := by
  have hd := (jarPair_law h δ).comp (jarBill_meas T)
  have mb : AEMeasurable (fun p : Ω × TrialField =>
      jarBill T (jarProposal (N p.1, B p.1) p.2).1) (P.prod (fieldLaw δ)) := hd.aemeasurable_fst
  calc
    _ ≤ 2 * ∫⁻ p : Ω × TrialField, jarBill T (jarProposal (N p.1, B p.1) p.2).1
        ∂P.prod (fieldLaw δ) := by
      have hm := (jarCount_aemeas h Λ δ T)
      rw [lintegral_prod _ hm, lintegral_prod _ mb,
        ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono_ae ?_
      filter_upwards [(depth_and_good h.1).2] with ω hw
      have hj := (readBox_spec hw Λ 0 T _).mpr rfl
      rw [jarCount_double (X := (N ω, B ω)) hj hw δ]
      gcongr with x
      exact jarCharge_bill (X := (N ω, B ω)) hj hw x
    _ = 2 * (6 * (T : ℝ≥0∞)) := congrArg _ (hd.lintegral_eq.trans (jarBill_mean h T))
    _ = _ := by rw [← mul_assoc]; norm_num

theorem jarCost (h : Inputs μ P N B) (Λ : Finset ℤ) (δ : unitInterval) (T : Time) :
    let C := fun p : Ω × TrialField =>
      (jarEligibleCount T (N p.1, B p.1) (readBox Λ 0 T (N p.1)) p.2 : ℝ)
    Integrable C (P.prod (fieldLaw δ)) ∧ (∫ p, C p ∂P.prod (fieldLaw δ)) ≤ 12 * (T : ℝ) := by
  intro C
  have hm : AEMeasurable C (P.prod (fieldLaw δ)) := by
    have := (jarCount_aemeas h Λ δ T).ennreal_toReal
    simpa only [ENNReal.toReal_natCast] using this
  have hn : 0 ≤ᵐ[P.prod (fieldLaw δ)] C := Eventually.of_forall fun _ => Nat.cast_nonneg _
  have he : (∫⁻ p, ENNReal.ofReal (C p) ∂P.prod (fieldLaw δ)) ≤ 12 * (T : ℝ≥0∞) := by
    simpa only [C, ENNReal.ofReal_natCast] using jarCost_upper h Λ δ T
  have hf : 12 * (T : ℝ≥0∞) ≠ ∞ := by finiteness
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
    (ne_top_of_le_ne_top hf he), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono hf he

end TetrominoDeposition.EveryJar
