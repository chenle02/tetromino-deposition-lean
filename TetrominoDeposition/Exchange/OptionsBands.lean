/-
Le Chen. One time band of a filled system reads only the same band of the
systems it is made of. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFill
public import TetrominoDeposition.Shells.Variables.Restrictions

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Exchange

open Cell (AxisZ RecordZ Copies)
open Shells
open Shells.Variables
open Shells.Selected

/-- Cropping to a band turns a cut at b into a cut at b minus the start of the band. -/
lemma crop_splice (I : Band) (b : Cell.Horizon) (x y : RecordZ) :
    crop I (Cell.splice b x y) =
      Cell.splice (fun p => b p - (inner I).toNNReal) (crop I x) (crop I y) := by
  funext p t
  simp only [crop,Cell.splice]
  set a := (inner I).toNNReal
  set s := (span I).toNNReal
  rcases le_total (b p) a with h | h
  · have h1 : min (a + min t s) (b p) = b p := min_eq_right (h.trans le_self_add)
    have h2 : min a (b p) = b p := min_eq_right h
    simp only [h1,h2,tsub_eq_zero_of_le h,min_zero,zero_min,add_zero]
    ring
  · obtain ⟨c,hc⟩ := le_iff_exists_add.mp h
    have h1 : min (a + min t s) (b p) = a + min (min t c) s := by
      rw [hc,min_add_add_left,min_right_comm]
    have h2 : min a (b p) = a := min_eq_left h
    have h3 : b p - a = c := by rw [hc,add_tsub_cancel_left]
    simp only [h1,h2,h3]
    ring

/-- The cuts seen from the start of a band. -/
def shiftCuts (I : Band) (bs : List PatchCut) : List PatchCut :=
  bs.map fun b i => b i - (inner I).toNNReal

lemma crop_chain (I : Band) (bs : List PatchCut) (z : RecordZ × RecordZ) :
    Prod.map (crop I) (crop I) (patchChain bs z) =
      patchChain (shiftCuts I bs) (Prod.map (crop I) (crop I) z) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Prod.map (crop I) (crop I) (Cell.halfSwap (patchHorizon b) (patchChain bs z)) =
      Cell.halfSwap (patchHorizon fun i => b i - (inner I).toNNReal)
        (patchChain (shiftCuts I bs) (Prod.map (crop I) (crop I) z))
    rw [← ih]
    exact Prod.ext (crop_splice I _ _ _) (crop_splice I _ _ _)

/-- The cuts of the box on the half of a band, seen from its start. -/
def bandCuts (lo hi : ℝ) (F : Set ℤ) (I : Band) : List PatchCut :=
  shiftCuts I (if I.1 then boxCuts lo hi F else boxCuts (-hi) (-lo) F)

/-- X with the clocks of Y in the box, paired with a third system. -/
def filled (lo hi : ℝ) (F : Set ℤ) (w : Copies × AxisZ) : Copies :=
  (fillBox lo hi F w.1.1 w.1.2,w.2)

/-- One band of three systems. -/
def readThree (I : Band) (w : Copies × AxisZ) : (RecordZ × RecordZ) × RecordZ :=
  (readBand I w.1,crop I (side I.1 w.2))

/-- The band I of the filled system is a function of the band I of the three systems. -/
theorem read_filled (lo hi : ℝ) (F : Set ℤ) (I : Band) (w : Copies × AxisZ) :
    readBand I (filled lo hi F w) =
      ((patchChain (bandCuts lo hi F I) (readThree I w).1).1,(readThree I w).2) := by
  obtain ⟨i,k⟩ := I
  cases i
  · have h := congrArg Prod.fst (crop_chain (false,k) (boxCuts (-hi) (-lo) F)
      (w.1.1.2,w.1.2.2))
    exact Prod.ext h rfl
  · have h := congrArg Prod.fst (crop_chain (true,k) (boxCuts lo hi F)
      (w.1.1.1,w.1.2.1))
    exact Prod.ext h rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}

lemma readThree_meas (I : Band) : Measurable (readThree I) :=
  ((band_meas I).comp measurable_fst).prodMk ((half_meas I).comp measurable_snd)

/-- The bands of three independent systems are independent. -/
theorem three_independent (h : MarkedClocks α P N B) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    ProbabilityTheory.iIndepFun readThree ((μ.prod μ).prod μ) := by
  intro Q μ
  have : IsProbabilityMeasure Q := stored_probability h
  have hp : MeasurePreserving (Prod.map id Prod.fst : Copies × Copies → Copies × AxisZ)
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod μ) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  refine (indep_pull hp readThree_meas).mp ?_
  exact (together_indep band_meas (bands_independent h)).comp (fun _ t => (t.1,t.2.1))
    fun _ => measurable_fst.prodMk (measurable_fst.comp measurable_snd)

/-- The arrays read from systems filled in boxes, one box for each radius, are independent
over the bands. The boxes may depend on the radius, the systems do not. -/
theorem filled_independent (h : MarkedClocks α P N B) {U : Readers} {D : ℝ}
    (hU : ∀ I j, Measurable (U D I j)) (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    ProbabilityTheory.iIndepFun
      (fun I w j => value U D I j (filled (lo j) (hi j) (F j) w)) ((μ.prod μ).prod μ) := by
  intro Q μ
  have e : (fun (I : Band) (w : Copies × AxisZ) (j : ℕ) =>
      value U D I j (filled (lo j) (hi j) (F j) w)) = fun I => (fun t j =>
        U D I j ((patchChain (bandCuts (lo j) (hi j) (F j) I) t.1).1,t.2)) ∘ readThree I := by
    funext I w j
    exact congrArg (U D I j) (read_filled _ _ _ I w)
  rw [e]
  exact (three_independent h).comp _ fun I => Measurable.of_eval fun j =>
    (hU I j).comp ((measurable_fst.comp ((patchChain_meas _).comp measurable_fst)).prodMk
      measurable_snd)

/-- At one radius the filled system, with its partner, has the law of two whole systems. -/
theorem filled_law (h : MarkedClocks α P N B) (lo hi : ℝ) (F : Set ℤ) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    MeasurePreserving (filled lo hi F) ((μ.prod μ).prod μ) (μ.prod μ) := by
  intro Q μ
  have : IsProbabilityMeasure Q := stored_probability h
  exact (measurePreserving_fst.comp (swapBox_law h lo hi F)).prod (MeasurePreserving.id μ)

/-- The tail of S1 at one radius holds after the filling, with the same constants. -/
theorem filled_tail (h : MarkedClocks α P N B) {U : Readers} :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    Exponential (μ.prod μ) U → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ D, 1 ≤ D → (∀ I j, Measurable (value U D I j)) → ∀ lo hi F I j y, 1 ≤ y →
        ((μ.prod μ).prod μ).real {w | y < value U D I j (filled lo hi F w)} ≤
          C * Real.exp (-c*y) := by
  intro Q μ ⟨C,c,hC,hc,ht⟩
  have : IsProbabilityMeasure Q := stored_probability h
  refine ⟨C,c,hC,hc,fun D hD hU lo hi F I j y hy => ?_⟩
  have e := (filled_law h lo hi F).measure_preimage
    (measurableSet_lt measurable_const (hU I j) : MeasurableSet {z | y < value U D I j z}).nullMeasurableSet
  calc
    _ = (μ.prod μ).real {z | y < value U D I j z} := congrArg ENNReal.toReal e
    _ ≤ (μ.prod μ).real {z | ∃ j, y < value U D I j z} := measureReal_mono fun z hz => ⟨j,hz⟩
    _ ≤ _ := ht D hD I y hy

end TetrominoDeposition.Exchange
