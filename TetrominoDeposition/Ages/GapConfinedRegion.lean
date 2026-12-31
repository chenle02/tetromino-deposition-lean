/-
Le Chen. The confined event reads only the two colours in the specified sites and slab. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedTime

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a t : ℝ}

namespace Confined

def sites (a T : Time) (z : ℤ) (W : ℝ) (i : Tag) : Set Time :=
  if |((i.1-z : ℤ):ℝ)| ≤ W then Ioc a (a+T) else ∅

def readAt (a : Time) (z : ℤ) (g : Observation → ℕ) : ClockField :=
  fun i u => g ((i.1+z,i.2),a,a+u)

lemma readAt_meas (a : Time) (z : ℤ) : Measurable (readAt a z) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

lemma read_tracks (n : Counts) (B : Bits) (a T : Time) (W : ℝ) (z : ℤ) :
    Tracks (readAt a z (region (sites a T z W) (fieldOf n B))) n B a T z W := by
  intro y hy e u hu
  have hs : Ioc a (a+u) ⊆ sites a T z W (y+z,e) := by
    simp only [sites,add_sub_cancel_right,ite_eq_left hy]
    exact Ioc_subset_Ioc_right (add_le_add_right hu a)
  have h : a ≤ a+u ∧ Ioc a (a+u) ⊆ sites a T z W (y+z,e) := ⟨le_self_add,hs⟩
  simp only [readAt,region,ite_eq_left h,fieldOf,elapsed]

def observations (X : Diagram Ω) (a t W : ℝ) (z : ℤ) :=
  region (sites (X.physical a) (X.physical t) z W) ∘ clocksOf X.N X.B

def accept (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) (z : ℤ) :=
  readAt (X.physical a) z ⁻¹' test X t W b pos

lemma accept_meas (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) (z : ℤ) :
    MeasurableSet (accept X a t W b pos z) :=
  readAt_meas _ _ (test_meas X t W b pos)

def trial (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) (z : ℤ) :=
  observations X a t W z ⁻¹' accept X a t W b pos z

lemma trial_iff {ω : Ω} (hn : regular (X.N ω)) (a t W b : ℝ) (pos : Bool) (z : ℤ) :
    ω ∈ trial X a t W b pos z ↔ shifted (X.N ω) (X.B ω) (X.physical a) (X.physical t)
      W b X.d (X.drift*t) pos z :=
  (read_tracks _ _ _ _ _ _).event_iff hn _ _ _ _

lemma trial_record (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) (z : ℤ) :
    trial X a t W b pos z =ᵐ[X.law] X.shiftedRecord a t z ⁻¹' test X t W b pos := by
  filter_upwards [regular_ae X.clocks.1] with ω hn
  exact (trial_iff hn a t W b pos z).trans
    ((tracks_record X a t W z ω).event_iff hn b X.d (X.drift*t) pos).symm

lemma trial_law (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W b : ℝ) (pos : Bool) (z : ℤ) :
    X.law.real (trial X a t W b pos z) = X.law.real (X.boxReward 0 t W b pos) := by
  have hd := (hk.2.1 a ha t ht z).trans (hk.2.1 0 le_rfl t ht 0).symm
  unfold Measure.real
  rw [measure_congr (trial_record X a t W b pos z),measure_congr (box_test X 0 t W b pos)]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq (test_meas X t W b pos))

end Confined

open Confined

lemma boxReward_reads (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) :
    ∃ U : Set (Observation → ℕ), MeasurableSet U ∧
      X.boxReward a t W b pos =ᵐ[X.law] observations X a t W 0 ⁻¹' U :=
  ⟨_,accept_meas X a t W b pos 0,
    (box_test X a t W b pos).trans (trial_record X a t W b pos 0).symm⟩

end TetrominoDeposition.Ages.Diagram
