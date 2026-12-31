/-
Le Chen. T:sh-order. Expected charge in independent streams. Book, Chapters 13 and
20. Adapted from Cell.OneRow, CommonSite, BillMean and IndependentBills.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Neighbour

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits}

lemma common_entry (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (q : ClockRow) (k : ℕ) :
    (∫⁻ ω, ∑' i, rowEntry u r T i k (parentRecord N B R ω,q) ∂P) =
      if k ∈ Finset.Ico (q r) (q T) then 3 else 0 := by
  by_cases hk : k ∈ Finset.Ico (q r) (q T)
  · simp only [rowEntry,hk,↓reduceIte]
    exact near_mass h hr u r (arrival_horizon _ _ _ _)
  simp [rowEntry,hk]

/-- At each arrival of a fixed discarded row, the sum over sites
of the three possible marked inputs has expectation three. -/
lemma common_row (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (q : ClockRow) :
    (∫⁻ ω, ∑' i, rowBill u r T i (parentRecord N B R ω,q) ∂P) =
      3 * ((q T - q r : ℕ) : ℝ≥0∞) := by
  let f (k : ℕ) (ω : Ω) := ∑' i, rowEntry u r T i k (parentRecord N B R ω,q)
  have mf (k : ℕ) : Measurable (f k) :=
    Measurable.tsum fun i => (rowEntry_meas u r T i k).comp
      ((parentRecord_meas h hr).prodMk measurable_const)
  have he (ω : Ω) : (∑' i, rowBill u r T i (parentRecord N B R ω,q)) =
      ∑' k, f k ω := tsum_comm
  simp_rw [he]
  rw [lintegral_tsum (fun k => (mf k).aemeasurable)]
  have ht (k : ℕ) : (∫⁻ ω, f k ω ∂P) =
      if k ∈ Finset.Ico (q r) (q T) then 3 else 0 := common_entry h hr u r T q k
  simp_rw [ht]
  rw [tsum_eq_sum (s:=Finset.Ico (q r) (q T)) (fun k hk => ite_eq_right hk),
    Finset.sum_congr rfl (fun k hk => ite_eq_left hk)]
  simp [mul_comm]

lemma one_row_law (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (i : ℤ) :
    let H := parentRecord N B R
    (∫⁻ z, rowBill u r T i (H z.1,N z.2 i) ∂P.prod P) =
      ∫⁻ z, rowBill u r T i (H z.1,N z.2 0) ∂P.prod P := by
  intro H
  let g := fun j : ℤ => fun z : Ω × Ω => (H z.1,N z.2 j)
  have hm : Measurable H := parentRecord_meas h hr
  have mn (j) : Measurable (g j) := (hm.comp measurable_fst).prodMk
    ((show Measurable (fun ω => N ω j) from h.1.1.eval).comp measurable_snd)
  have he (j) : (P.prod P).map (g j) = (P.map H).prod (P.map fun ω => N ω j) :=
    (Measure.map_prod_map P P hm h.1.1.eval).symm
  have hd : IdentDistrib (g i) (g 0) (P.prod P) (P.prod P) := by
    refine ⟨(mn i).aemeasurable,(mn 0).aemeasurable,?_⟩
    rw [he,he,site_law h.1 h.1 i 0]
  exact (hd.comp (rowBill_meas u r T i)).lintegral_eq

lemma sum_rows (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) :
    let H := parentRecord N B R
    (∫⁻ z, fullBill u r T (H z.1,H z.2) ∂P.prod P) =
      ∫⁻ z, ∑' i, rowBill u r T i (H z.1,N z.2 0) ∂P.prod P := by
  intro H
  have hm : Measurable H := parentRecord_meas h hr
  have mf (i j : ℤ) : Measurable fun z : Ω × Ω => rowBill u r T i (H z.1,N z.2 j) :=
    (rowBill_meas u r T i).comp ((hm.comp measurable_fst).prodMk
      ((show Measurable (fun ω => N ω j) from h.1.1.eval).comp measurable_snd))
  have he (z : Ω × Ω) : fullBill u r T (H z.1,H z.2) =
      ∑' i, rowBill u r T i (H z.1,N z.2 i) := tsum_prod' (f:=entryBill u r T (H z.1,H z.2))
  simp_rw [he]
  rw [lintegral_tsum (fun i => (mf i i).aemeasurable),
      lintegral_tsum (fun i => (mf i 0).aemeasurable)]
  exact tsum_congr fun i => one_row_law h hr u r T i

lemma independent_bill (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (hrt : r ≤ T) :
    let H := parentRecord N B R
    (∫⁻ z, fullBill u r T (H z.1,H z.2) ∂P.prod P) = 3 * (↑(T-r) : ℝ≥0∞) := by
  intro H
  have hm : Measurable H := parentRecord_meas h hr
  have mf : Measurable fun z : Ω × Ω => ∑' i, rowBill u r T i (H z.1,N z.2 0) :=
    Measurable.tsum fun i => (rowBill_meas u r T i).comp
      ((hm.comp measurable_fst).prodMk
        ((show Measurable (fun ω => N ω 0) from h.1.1.eval).comp measurable_snd))
  rw [sum_rows h hr,lintegral_prod_symm' _ mf]
  change (∫⁻ w, ∫⁻ ω, ∑' i, rowBill u r T i (parentRecord N B R ω,N w 0) ∂P ∂P) = _
  simp_rw [common_row h hr]
  rw [lintegral_const_mul' _ _ (by norm_num),window_count_mean h hrt]

lemma actual_bill (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (δ : unitInterval) (u : ℝ) (hrt : r ≤ T) :
    let H := parentRecord N B R
    let G := fullBill u r T ∘ splitPair H
    AEMeasurable G (P.prod (fieldLaw δ)) ∧
      (∫⁻ z, G z ∂P.prod (fieldLaw δ)) = 3 * (↑(T-r) : ℝ≥0∞) := by
  intro H G
  have hd := (pair_distribution h hr δ).comp (fullBill_meas u r T)
  exact ⟨hd.aemeasurable_fst,hd.lintegral_eq.trans (independent_bill h hr u hrt)⟩

end TetrominoDeposition.Sh.Meeting.Box
