/-
Le Chen. T:sh-order. Combine the redraw costs at all possible changes of label for one
price. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Cell.RedrawTarget
public import TetrominoDeposition.Sh.Contacts.Order
public import TetrominoDeposition.Sh.Contacts.ReaderPrefix
public import TetrominoDeposition.Sh.Contacts.Observed
public import TetrominoDeposition.Sh.Contacts.WeightedPrefix

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (Bits ClockField fieldOf stream_measurable restart_meas)
open Cell.Redraw (TestList failed gate)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
    {s t : Time} {A B : Sources} {om c₀ K c h J D c' : ℝ}
    {lev : ℤ → ℕ → ℕ} {u : ℤ → ℕ → Time} {z : ℤ → ℕ → ℤ}
    {F : ℤ → ℕ → Set ClockField} {G : ℤ → Set ClockField}

/-- All tests at the opposite-colour site are active. -/
def badGate (N : Ω → Counts) (s : Time) (G : ℤ → Set ClockField)
    (F : ℤ → ℕ → Set ClockField) : Set Ω :=
  ⋃ i, gate N (fun _ => full) s (G i) ∩
    {p | fieldOf (N p) full ∈ failed s (fun _ => univ) (F i)}

private lemma full_field_meas (mN : Measurable N) :
    Measurable (fun p => fieldOf (N p) full) := by
  have m : Measurable (fun z : Counts × Bits => fieldOf z.1 z.2) :=
    Measurable.of_eval fun i => (stream_measurable i.2).eval
  exact m.comp (mN.prodMk measurable_const)

private lemma gate_meas (mN : Measurable N) {E : Set ClockField}
    (mE : MeasurableSet E) : MeasurableSet (gate N (fun _ => full) s E) :=
  ((restart_meas (fun _ => s)).comp (full_field_meas mN)) mE

lemma badGate_meas (mN : Measurable N) (mG : ∀ i, MeasurableSet (G i))
    (htests : ∀ i, TestList P N (fun _ => full) s i om c₀ K c h
      (lev i) (u i) (z i) (fun _ => univ) (F i)) :
    MeasurableSet (badGate N s G F) := by
  refine MeasurableSet.iUnion fun i => (gate_meas (s := s) mN (mG i)).inter ?_
  refine (full_field_meas mN) (show MeasurableSet (failed s (fun _ => univ) (F i)) from ?_)
  have e : failed s (fun _ => univ) (F i) = ⋃ l, F i l := by
    ext x
    simp only [failed, mem_ofPred_eq, mem_univ, true_and, mem_iUnion]
  rw [e]
  refine MeasurableSet.iUnion fun l => ?_
  obtain ⟨Y,mY,eY⟩ := ((htests i).1 l).2.2.1
  rw [eY]
  exact Cell.region_meas _ mY

private lemma sum_gate_le {H : ℤ → Set Ω} (mH : ∀ i, MeasurableSet (H i))
    (unique : ∀ᵐ p ∂P, ∀ i j, p ∈ H i → p ∈ H j → i = j) (W : Ω → ℝ≥0∞) :
    (∑' i, ∫⁻ p in H i, W p ∂P) ≤ ∫⁻ p, W p ∂P := by
  have hd : Pairwise (fun i j => AEDisjoint P (H i) (H j)) := by
    intro i j hij
    change P (H i ∩ H j) = 0
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [unique] with p hp h
    exact hij (hp i j h.1 h.2)
  rw [← lintegral_iUnion₀ (fun i => (mH i).nullMeasurableSet) hd]
  exact setLIntegral_le_lintegral _ _

/-- The hypothesis hred is the single-site conclusion of AnchorRedraw
applied to each site's own tests. The gate is retained on the right until
after the dyadic sum is exchanged with the sum over sites. -/
lemma bad_gate_sum [IsProbabilityMeasure P] (hp : PathMaxima) (hc : Clocks P N)
    (hst : s ≤ t) (hAB : Separated A B) (a : ℤ) (k : ℕ)
    (htests : ∀ i, TestList P N (fun _ => full) s i om c₀ K c h
      (lev i) (u i) (z i) (fun _ => univ) (F i))
    (hred : ∀ (i : ℤ) (U : Set ClockField), MeasurableSet U →
      let H := gate N (fun _ => full) s U
      let E := {p | fieldOf (N p) full ∈ failed s (fun _ => univ) (F i)}
      (∫⁻ p in H ∩ E, weight (N p) t A B a h k s ∂P) ≤
        ∑' j : ℕ, if h ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
            (∫⁻ p in H, weight (N p) t A B a (D * 2^j) k s ∂P) else 0) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ p, good (N p) → (p ∈ E ↔ ∃ i,
        opposite (priced (N p) t s A B a i) (priced (N p) t s A B a (i+1)) ∧
        fieldOf (N p) full ∈ failed s (fun _ => univ) (F i))) ∧
      (∫⁻ p in E, weight (N p) t A B a h k s ∂P) ≤
        ∑' j : ℕ, if h ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
            (∫⁻ p, weight (N p) t A B a (D * 2^j) k s ∂P) else 0 := by
  choose G mG hG using opposite_reader hp hst A B a
  let H := fun i => gate N (fun _ => full) s (G i)
  have mH (i : ℤ) : MeasurableSet (H i) := gate_meas hc.1 (mG i)
  have unique : ∀ᵐ p ∂P, ∀ i j, p ∈ H i → p ∈ H j → i = j := by
    filter_upwards [(depth_and_good hc).2] with p hn i j hi hj
    exact (arrivalMonge hp hn hst hAB).opposite_unique ((hG i _ hn).mp hi) ((hG j _ hn).mp hj)
  refine ⟨badGate N s G F, badGate_meas hc.1 mG htests, ?_, ?_⟩
  · intro p hn
    rw [badGate, mem_iUnion]
    exact exists_congr fun i => and_congr (hG i _ hn) Iff.rfl
  · unfold badGate
    refine (lintegral_iUnion_le _ _).trans
      ((tsum_le_tsum fun i => hred i (G i) (mG i)).trans ?_)
    rw [tsum_comm]
    refine tsum_le_tsum fun j => ?_
    by_cases hj : h ≤ D * 2^j
    · simp only [ite_eq_left hj, ENNReal.tsum_mul_left]
      exact mul_le_mul_right (sum_gate_le mH unique
        (fun p => weight (N p) t A B a (D * 2^j) k s)) _
    · simp [hj]

end TetrominoDeposition.Sh.Contacts
