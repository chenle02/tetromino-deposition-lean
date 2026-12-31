/-
Le Chen. T:sh-order. Charging a discarded ring to three inputs. Book, Chapters 13 and
20. Adapted from Cell.MarkedNeighbours, AverageNeighbours and DiscardedRows.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.BoxReader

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

def openLabel (u : ℝ) (r T : Time) (p : ParentHistory) (v : Time) (i : ℤ) : ℝ≥0∞ :=
  if readSite u r T false p.1.1 v i = 0 then 1 else 0

def nearLabels (u : ℝ) (r T : Time) (p : ParentHistory) (v : Time) (i : ℤ) :=
  openLabel u r T p v (i-1) + openLabel u r T p v i + openLabel u r T p v (i+1)

lemma nearLabels_meas (u : ℝ) (r T : Time) (i : ℤ) :
    Measurable fun a : ParentHistory × Time => nearLabels u r T a.1 a.2 i := by
  have hm (j : ℤ) : Measurable fun a : ParentHistory × Time =>
      openLabel u r T a.1 a.2 j :=
    Measurable.ite (measurableSet_eq_fun
      (site_meas measurable_fst.fst.fst measurable_snd u r T false j) measurable_const)
      measurable_const measurable_const
  exact ((hm (i-1)).add (hm i)).add (hm (i+1))

lemma eligible_label (hp : good p.1.1) (hv : v ≤ T)
    (he : eligible u r v p.1.1 i = true) : 1 ≤ nearLabels u r T p v i := by
  obtain ⟨j,hj,ho⟩ := eligible_near he
  have hj' : openLabel u r T p v j = 1 := by simp [openLabel,open_read hp hv,ho]
  rw [abs_le] at hj
  have hh : j = i-1 ∨ j = i ∨ j = i+1 := by omega
  rw [← hj',nearLabels]
  rcases hh with h|h|h <;> rw [h]
  · exact le_add_right (le_add_right le_rfl)
  · exact le_add_right (le_add_left le_rfl)
  · exact le_add_left le_rfl

lemma total_near (u : ℝ) (r T : Time) (p : ParentHistory) (v : Time) :
    (∑' i, nearLabels u r T p v i) = 3 * ∑' i, openLabel u r T p v i := by
  have h (a : ℤ) : (∑' i, openLabel u r T p v (i+a)) = ∑' i, openLabel u r T p v i :=
    (Equiv.addRight a).tsum_eq _
  simp only [nearLabels,sub_eq_add_neg,tsum_add,h]
  rw [show (3:ℝ≥0∞) = 2+1 by norm_num,add_mul,two_mul,one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits}

/-- The row reader is defined for every row, including irregular
inputs whose queried time is before the cut. Such a query gives the
empty interval, just as the cut at the query itself does. -/
lemma open_mass (h : MarkedClocks α P N B) (_hr : Priorities β P N B R)
    (u : ℝ) (r : Time) (hv : v ≤ T) :
    (∫⁻ ω, ∑' i, openLabel u r T (parentRecord N B R ω) v i ∂P) = 1 := by
  have hz := (transfer h.1 u (min_le_right r v) (measurable_const (a:=(1:ℝ≥0∞)))).2
  have hw : Ioc (min r v) v = Ioc r v := by
    rcases le_total r v with le|le
    · rw [min_eq_left le]
    · rw [min_eq_right le,Ioc_eq_empty_of_le le,Ioc_self]
  have he : ∀ᵐ ω ∂P, ∀ i, ¬ring (N ω) i v := ae_all_iff.mpr fun i => quiet_at h.1 i v
  refine Eq.trans ?_ (hz.trans (by simp))
  apply lintegral_congr_ae
  filter_upwards [(depth_and_good h.1).2,he] with ω hp ho
  apply tsum_congr
  intro i
  have hx : anchorAncestor u (min r v) v (N ω) i = oldRoot u r v (N ω) i := by
    rw [← no_launch hp u r (ho i)]
    unfold anchorAncestor
    rw [hw]
  change (if readSite u r T false (N ω) v i = 0 then (1:ℝ≥0∞) else 0) =
    (anchorDescendants u (min r v) v (N ω)).indicator (fun _ => 1) i
  simp only [open_read hp hv,indicator,anchorDescendants,mem_ofPred_eq,hx]

lemma near_mass (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r : Time) (hv : v ≤ T) :
    (∫⁻ ω, ∑' i, nearLabels u r T (parentRecord N B R ω) v i ∂P) = 3 := by
  simp_rw [total_near]
  rw [lintegral_const_mul' _ _ (by norm_num),open_mass h hr u r hv,mul_one]

def rowEntry (u : ℝ) (r T : Time) (i : ℤ) (k : ℕ) (a : ParentHistory × ClockRow) :
    ℝ≥0∞ :=
  if k ∈ Finset.Ico (a.2 r) (a.2 T) then
    nearLabels u r T a.1 (arrival (fun _ => a.2) 0 T k) i
  else 0

lemma rowEntry_meas (u : ℝ) (r T : Time) (i : ℤ) (k : ℕ) :
    Measurable (rowEntry u r T i k) := by
  refine row_entry_test (G:=fun a => arrival (fun _ => a) 0 T k)
    (F:=fun p t => nearLabels u r T p t i)
    (b:=fun a => k ∈ Finset.Ico (a.2 r) (a.2 T)) (row_arrival_meas T k)
    (nearLabels_meas u r T i) ?_
  simp only [Finset.mem_Ico,ofPred_and]
  exact (measurableSet_le measurable_snd.eval measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd.eval)

def rowBill (u : ℝ) (r T : Time) (i : ℤ) (a : ParentHistory × ClockRow) :=
  ∑' k, rowEntry u r T i k a

def entryBill (u : ℝ) (r T : Time) (a : ParentHistory × ParentHistory) (z : Slot) :=
  rowEntry u r T z.1 z.2 (a.1,a.2.1.1 z.1)

def fullBill (u : ℝ) (r T : Time) (a : ParentHistory × ParentHistory) :=
  ∑' z, entryBill u r T a z

lemma rowBill_meas (u : ℝ) (r T : Time) (i : ℤ) :
    Measurable (rowBill u r T i) :=
  Measurable.tsum (rowEntry_meas u r T i)

lemma fullBill_meas (u : ℝ) (r T : Time) : Measurable (fullBill u r T) :=
  Measurable.tsum fun z => (rowEntry_meas u r T z.1 z.2).comp
    (measurable_fst.prodMk measurable_snd.fst.fst.eval)

end TetrominoDeposition.Sh.Meeting.Box
