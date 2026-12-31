/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Measurable integrals and loss dominated
by the full charge. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

variable {s : Exchange.Sample Ω} {ω : Ω} {L : ℝ}

lemma charge_meas (hr : s.Regular) :
    Measurable (fun x : Cut × Ω => charge s x.2 x.1) :=
  (hr.price.div_const 16).add hr.meeting

lemma debit_meas (hr : s.Regular) (L : ℝ) :
    Measurable (fun x : Cut × Ω => debit s L x.2 x.1) :=
  (hr.price.div_const 16).sub ((hr.capped _).div_const 16)

lemma Reads.weight_meas (h : Reads s d m ω) (hr : s.Regular) :
    AEStronglyMeasurable (d.weight m) (cuts 1 d.H) := by
  have hq : Measurable (charge s ω) := (charge_meas hr).comp measurable_prodMk_right
  exact hq.aestronglyMeasurable.congr (h.2.2.mono fun _ ho => ho.2.2.2.1.symm)

lemma mass_meas (U : PriceUnits) (hN : Clocks P N) (hd : d.Allowed S C₀ c₀) (V : Set Cut) :
    AEStronglyMeasurable (fun ω => d.mass (N ω) V) P := by
  obtain ⟨s,hr,h⟩ := read U hN hd
  have hm : StronglyMeasurable fun ω => ∫ o in V, charge s ω o ∂cuts 1 d.H :=
    (charge_meas hr).stronglyMeasurable.integral_prod_left'
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [h] with ω hw
  exact integral_congr_ae (ae_restrict_of_ae (hw.2.2.mono fun _ ho => ho.2.2.2.1.symm))

lemma loss_meas (U : PriceUnits) (hN : Clocks P N) (hd : d.Allowed S C₀ c₀) (hL : 0 < L) :
    AEStronglyMeasurable (fun ω => d.loss (N ω) L) P := by
  obtain ⟨s,hr,h⟩ := read U hN hd
  have hm : StronglyMeasurable fun ω => ∫ o, debit s L ω o ∂cuts 1 d.H :=
    (debit_meas hr L).stronglyMeasurable.integral_prod_left'
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [h] with ω hw
  exact integral_congr_ae (hw.2.2.mono fun _ ho => (ho.2.2.2.2 L hL).symm)

lemma Reads.removed_range (h : Reads s d m ω) (hr : s.Regular) (hL : 0 < L) :
    ∀ᵐ o ∂cuts 1 d.H, d.removed m L o ∈ Icc 0 (d.weight m o) := by
  filter_upwards [h.2.2] with o ho
  rw [ho.2.2.2.2 L hL,ho.2.2.2.1]
  unfold debit charge
  have h4 : 0 < 4*L := by positivity
  exact ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right (hr.capped_le _ _ _ h4) (by norm_num)),
    (sub_le_self _ (div_nonneg (hr.capped_nonneg _ _ _ h4) (by norm_num))).trans
      (le_add_of_nonneg_right (hr.meeting_nonneg o ω))⟩

lemma Reads.loss_range (h : Reads s d m ω) (hr : s.Regular) (hL : 0 < L)
    (hi : Integrable (d.weight m) (cuts 1 d.H)) :
    Integrable (d.removed m L) (cuts 1 d.H) ∧ d.loss m L ∈ Icc 0 (d.mass m univ) := by
  have hm : Measurable (debit s L ω) := (debit_meas hr L).comp measurable_prodMk_right
  have hb := h.removed_range hr hL
  have hd : Integrable (d.removed m L) (cuts 1 d.H) := by
    refine hi.mono' (hm.aestronglyMeasurable.congr (h.2.2.mono fun _ ho =>
      (ho.2.2.2.2 L hL).symm)) ?_
    filter_upwards [hb] with o ho
    rw [Real.norm_eq_abs,abs_of_nonneg ho.1]
    exact ho.2
  rw [Data.mass,Measure.restrict_univ]
  exact ⟨hd,integral_nonneg_of_ae (hb.mono fun _ ho => ho.1),
    integral_mono_ae hd hi (hb.mono fun _ ho => ho.2)⟩

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
