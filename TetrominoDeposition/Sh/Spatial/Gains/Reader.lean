/-
Le Chen. Read a contact together with a counted site. Book, Chapter 20. Every fixed
cut includes its launch in the continuation. The reader also works at the endpoints.
-/
module

public import TetrominoDeposition.Sh.Spatial.PartsTarget
public import TetrominoDeposition.Sh.Contacts.Reader
public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment.Gains

open Graphical Contacts.Reader

/-- The whole interval, independent of the variable cut. -/
private def fullValue (t : Time) (j : ℤ) (z : Record) : ℝ :=
  (decode (code fun k => ∃ x, reaches z.1 t 0 t x j k)).unbotD 0

private lemma fullValue_read (t : Time) (j : ℤ) : Readable (fullValue t j) := by
  have m : Readable (fun z : Record => decode (code fun k => ∃ x, reaches z.1 t 0 t x j k)) :=
    read_peak fun k => test_exists fun x =>
      reaches_meas measurable_fst measurable_const measurable_const t x j k
  exact m.map fun v => v.unbotD 0

private def markedSite (t : Time) (n : ℕ) (a : ℤ) (h : ℝ) (i : ℤ) : Set Record :=
  event t [(0,0)] [(n,0)] a h ∩
    {z | ((max (fullValue t 0 z) (a + fullValue t n z) - h : ℝ) : WithBot ℝ) ≤
      value t [(0,0)] [(n,0)] a i z}

private lemma markedSite_meas (t : Time) (n : ℕ) (a : ℤ) (h : ℝ) (i : ℤ) :
    MeasurableSet (markedSite t n a h i) := by
  have threshold := (fullValue_read t 0).map₂ (fullValue_read t n)
    (fun x y => ((max x (a + y) - h : ℝ) : WithBot ℝ))
  exact (event_meas _ _ _ _ _).inter
    (threshold (fun z u => u ≤ value t [(0,0)] [(n,0)] a i z) fun u =>
      (value_read t [(0,0)] [(n,0)] a i) (fun _ v => u ≤ v) fun v => test_const (u ≤ v))

private lemma markedSite_iff {x : Counts} (hx : good x) {t : Time} {r : ℝ}
    (hrt : r.toNNReal ≤ t) (n : ℕ) (a : ℤ) (h : ℝ) (i : ℤ) :
    (x,r) ∈ markedSite t n a h i ↔ contact x t r.toNNReal n a h ∧
      ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤ total x t r.toNNReal n a i := by
  have he (D : Contacts.Sources) (j : ℤ) :
      arrive t D j (x,r) = Contacts.arrivalScore x t r.toNNReal D j := by
    simp only [arrive,Contacts.arrivalScore,read_best_eq pathMaxima hx hrt (le_refl t)]
  have hl (j : ℤ) : labels t [(0,0)] [(n,0)] a j (x,r) =
      Contacts.priced x t r.toNNReal [(0,0)] [(n,0)] a j := by
    simp only [labels,Contacts.priced,he]
  have hv (j : ℤ) : value t [(0,0)] [(n,0)] a j (x,r) =
      Contacts.total x t r.toNNReal [(0,0)] [(n,0)] a j := by
    simp only [value,hl,read_free_eq pathMaxima scoreMaxima hx hrt,
      Contacts.total,Contacts.continuation]
  have hf (j : ℤ) : fullValue t j (x,r) = AnchorTest.free x t j := by
    simp only [fullValue,read_free_eq pathMaxima scoreMaxima hx (le_refl t),
      WithBot.unbotD_coe,Contacts.continuation,AnchorTest.free]
  change _ ↔ contact x t r.toNNReal n a h ∧
    ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤
      Contacts.total x t r.toNNReal [(0,0)] [(n,0)] a i
  simp only [markedSite,mem_inter_iff,event,mem_ofPred_eq,hl,hv,hf,contact,Contacts.Contact,optimum]

/-- A reader on the original count space, valid on every good record. -/
lemma counted_reader {t s : Time} (hst : s ≤ t) (n : ℕ) (a : ℤ) (h : ℝ) (i : ℤ) :
    ∃ E : Set Counts, MeasurableSet E ∧ ∀ x, good x → (x ∈ E ↔
      contact x t s n a h ∧ ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤ total x t s n a i) := by
  have m : Measurable (fun x : Counts => (x,(s:ℝ))) := measurable_id.prodMk measurable_const
  refine ⟨_,m (markedSite_meas t n a h i),fun x hx => ?_⟩
  have hh := markedSite_iff hx (t := t) (r := (s:ℝ)) (by rwa [Real.toNNReal_coe]) n a h i
  rw [Real.toNNReal_coe] at hh
  exact hh

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

lemma counted_null (hc : Clocks P N) {t s : Time} (hst : s ≤ t)
    (n : ℕ) (a : ℤ) (h : ℝ) (i : ℤ) :
    NullMeasurableSet {ω | contact (N ω) t s n a h ∧
      ((optimum (N ω) t n a - h : ℝ) : WithBot ℝ) ≤ total (N ω) t s n a i} P := by
  obtain ⟨E,mE,hE⟩ := counted_reader hst n a h i
  refine (hc.1 mE).nullMeasurableSet.congr ?_
  filter_upwards [(depth_and_good hc).2] with ω hω
  exact hE _ hω

lemma counted_prob_ae (hc : Clocks P N) (t : Time) (n : ℕ) (a : ℤ) (h : ℝ) (i : ℤ) :
    AEMeasurable (fun r : ℝ => P {ω | contact (N ω) t r.toNNReal n a h ∧
      ((optimum (N ω) t n a - h : ℝ) : WithBot ℝ) ≤ total (N ω) t r.toNNReal n a i})
      (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) := by
  have m : Measurable (fun z : Ω × ℝ => (N z.1,z.2)) :=
    (hc.1.comp measurable_fst).prodMk measurable_snd
  have mm := measurable_measure_prodMk_right (μ := P) (m (markedSite_meas t n a h i))
  refine mm.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  apply measure_congr
  filter_upwards [(depth_and_good hc).2] with ω hω
  exact markedSite_iff hω (Real.toNNReal_le_iff_le_coe.mpr hr.2) n a h i

end TetrominoDeposition.Sh.AnchorMoment.Gains
