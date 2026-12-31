/-
Le Chen. Reflection preserves confinement and interchanges weak endpoint orders. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedTime
public import TetrominoDeposition.Cell.ReflectInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace Confined

lemma neg_trace (cs : List ℤ) (y : ℤ) (j : ℕ) :
    tracedSites (cs.map Neg.neg) (-y) j = -tracedSites cs y j := by
  induction cs generalizing y j with
  | nil => rfl
  | cons c cs ih =>
    cases j with
    | zero => rfl
    | succ j => simpa only [List.map_cons,tracedSites,neg_add] using ih (y+c) j

lemma neg_shift {n : Counts} {B : Bits} {a T : Time} {W b d r : ℝ} {pos : Bool}
    (h : shifted n B a T W b d r pos 0) :
    shifted (reflectCounts n) (reflectBits B) a T W b d r (!pos) 0 := by
  obtain ⟨x,y,hx,hy,hs,cs,k,hw,hc,hq⟩ := h
  refine ⟨-x,-y,by simpa using hx,by simpa using hy,?_,cs.map Neg.neg,k,?_,?_,hq⟩
  · cases pos <;> simpa using hs
  · simpa only [add_zero] using reflect_route hw
  · intro j
    simpa only [neg_trace,Int.cast_neg,abs_neg] using
      (show |(tracedSites cs y j : ℝ)| ≤ W from hc j)

lemma neg_cut {n : Counts} {B : Bits} (hn : regular n) (hr : regular (reflectCounts n))
    (a T : Time) (W b d r : ℝ) :
    cut a T (n,B) ∈ event T W b d r true ↔
      cut a T (reflectCounts n,reflectBits B) ∈ event T W b d r false := by
  rw [(cut_tracks _ _ _ _ _).event_iff hn, (cut_tracks _ _ _ _ _).event_iff hr]
  exact ⟨neg_shift,fun h => by
    simpa only [reflectCounts_twice,reflectBits_twice,Bool.not_false] using neg_shift h⟩

end Confined

open Confined

variable {Ω : Type*} [MeasurableSpace Ω]

lemma boxReward_reflect (X : Diagram Ω) (a t W b : ℝ) :
    X.law.real (X.boxReward a t W b true) = X.law.real (X.boxReward a t W b false) := by
  let f := cut (X.physical a) (X.physical t)
  let g := fun ω => f (reflectCounts (X.N ω),reflectBits (X.B ω))
  have hd := (spatial_record_law X.clocks).comp (cut_meas (X.physical a) (X.physical t))
  have he (ω : Ω) : X.shiftedRecord a t 0 ω = f (X.N ω,X.B ω) := by
    funext i u
    simp only [f,shiftedRecord,add_zero,Prod.mk.eta,piece,cut]
  have ht : X.shiftedRecord a t 0 ⁻¹' test X t W b true =ᵐ[X.law] g ⁻¹' test X t W b false := by
    filter_upwards [regular_ae X.clocks.1,regular_ae (reflect_inputs X.clocks).1] with ω hn hr
    rw [mem_preimage,he]
    exact neg_cut hn hr _ _ _ _ _ _
  have hf : X.shiftedRecord a t 0 = f ∘ (fun ω => (X.N ω,X.B ω)) := funext he
  unfold Measure.real
  rw [measure_congr (box_test X a t W b true),measure_congr (box_test X a t W b false),
    measure_congr ht,hf]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq (test_meas X t W b false))

end TetrominoDeposition.Ages.Diagram
