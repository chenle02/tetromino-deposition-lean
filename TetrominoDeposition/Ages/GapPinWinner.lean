/-
Le Chen. A measurable maximizing start with an integrable displacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSetup
public import TetrominoDeposition.Ages.CutCopiesWinner
import TetrominoDeposition.Ages.GuardPenaltyStep
import TetrominoDeposition.Ages.TailMoment

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ}

lemma pin_winner (G : X.GapSetup ν cap) (ht : 1 ≤ t) :
    ∃ Z : Ω → ℤ, Measurable Z ∧
      (∀ᵐ ω ∂X.law, X.HasScore 0 t 0 (Z ω) 0 ω (X.score 0 t 0 0 ω)) ∧
      Integrable (fun ω => |(Z ω:ℝ)|) X.law ∧
      ∀ z : ℝ, 1 ≤ z → X.law.real {ω | G.D*z*X.width 0 (1/8) cap t < |(Z ω:ℝ)|}
        ≤ G.D*Real.exp (-G.d*z) := by
  have ht' := zero_le_one.trans ht
  obtain ⟨I,hi,hr⟩ := (X.future_sees G.line G.kernel le_rfl le_rfl t).choose_winner
    G.kernel le_rfl ht' 0 0
  have hm : AEMeasurable I X.law :=
    aemeasurable_to_countable' fun i => (hr i).nullSet (X.clock_cut G.line 0).2.1
  let Z := hm.mk I
  have hZ : Measurable Z := hm.measurable_mk
  have hw : ∀ᵐ ω ∂X.law, X.HasScore 0 t 0 (Z ω) 0 ω (X.score 0 t 0 0 ω) := by
    filter_upwards [hi,hm.ae_eq_mk] with ω hω he
    rw [he] at hω
    exact hω
  have hb (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | G.D*z*X.width 0 (1/8) cap t < |(Z ω:ℝ)|} ≤ G.D*Real.exp (-G.d*z) := by
    refine le_trans ?_ (G.stat.1 t ht z hz)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hw,G.kernel.1] with ω hω hn h
    exact ⟨0,⟨le_rfl,ht'⟩,Z ω,_,h,by simpa only [sub_zero] using hω,
      by rw [score_instant hn.1 hn.2,zero_add]⟩
  have hf : Measurable (fun ω => |(Z ω:ℝ)|) :=
    (measurable_of_countable (fun i : ℤ => |(i:ℝ)|)).comp hZ
  refine ⟨Z,hZ,hw,?_,hb⟩
  refine (tail_moments hf.aemeasurable (Eventually.of_forall fun _ => abs_nonneg _)
    G.hd (mul_pos G.hD (G.W_pos ht)) (C := G.D) ?_).1
  intro z hz
  rw [mul_left_comm,← mul_assoc]
  exact hb z hz

end TetrominoDeposition.Ages.Diagram.GapSetup
