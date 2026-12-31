/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.WindIdentities
public import TetrominoDeposition.Cell.ElapsedRings

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma min_before (f : Film) (z : ℤ) (hr : 0 < r) (ht : r ≤ t) :
    leftLim (fun u => frames f z (min u t)) r = leftLim (frames f z) r := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,hr⟩
  apply leftLim_eq_of_tendsto
  refine ((f.property.1 z).2.1.tendsto_leftLim r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact congrArg (frames f z) (min_eq_left (le_trans (le_of_lt (show u < r from hu)) ht)).symm

lemma fire_early (f : Film) (hr : 0 < r) (ht : r ≤ t) :
    fired (early t f) z r e ↔ fired f z r e := by
  change (0 < r ∧ leftLim (fun u => frames f z (min u t)) r <
    frames f z (min r t)) ∧
    (if leftLim (fun u => frames f z (min u t)) r < frames f z t then
        (tape f).2 (z,leftLim (fun u => frames f z (min u t)) r) else (19,false)) = e ↔ _
  rw [min_before f z hr ht,min_eq_left ht]
  apply and_congr_right
  intro h
  have hy : leftLim (frames f z) r < frames f z t :=
    lt_of_lt_of_le h.2 ((f.property.1 z).2.1 ht)
  rw [ite_eq_left hy]

lemma fire_late (hf : regular (frames f)) (hr : t < r) :
    fired (late t f) z (r-t) e ↔ fired f z r e := by
  have h : fired (late t f) z (r-t) e ↔ fired f z (t+(r-t)) e :=
    resume_fire hf (tsub_pos_of_lt hr)
  rwa [add_tsub_cancel_of_le hr.le] at h

lemma fire_excerpt (hf : regular (frames f)) (hr : t < r) (hs : r ≤ t+s) :
    fired (excerpt t s f) z (r-t) e ↔ fired f z r e :=
  (fire_early (late t f) (tsub_pos_of_lt hr)
    (tsub_le_iff_right.mpr (by rwa [add_comm]))).trans (fire_late hf hr)

end Chord

end TetrominoDeposition.Cell
