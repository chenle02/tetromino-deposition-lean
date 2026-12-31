/-
Le Chen. A shortfall at one site and a rise anywhere on the interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapBoxExpLaw
public import TetrominoDeposition.Ages.Spread
public import TetrominoDeposition.Ages.WinnerTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ} (G : X.GapSetup ν cap)

lemma box_max_tail (ht : 1 ≤ t) (F : Finset ℤ) (hF : F.Nonempty)
    (hw : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ X.width 0 (1/8) cap t) (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | z < |(X.boxMax 0 t F hF ω - t*X.speed 0)/
      (G.K*X.envelope 0 (1/8) t)|} ≤ 2*G.K*Real.exp (-G.k*z) := by
  obtain ⟨l,D,hl,hD,_,_,hd,hl',htail,_⟩ := flat_terminal G.scores G.ha G.horizons ht
  let y := F.max' hF
  have hy : y ∈ F := F.max'_mem hF
  have ht₀ := zero_le_one.trans ht
  have hn := winner_shortfall G.line htail ht₀ hz y
  have hp := tails_piece G.kernel htail ht₀ hl hD le_rfl
    (right_mem_Icc.mpr ht₀) hz F (fun i hi j hj => (hw i hi j hj).trans hl')
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add hn hp).trans_eq (by ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [G.kernel.1] with ω hω h
  have hB := mul_pos G.hK (G.B_pos ht)
  rw [abs_div,abs_of_pos hB,lt_div_iff₀ hB] at h
  have hs := (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hz)).trans_lt h
  rcases lt_abs.mp hs with hs | hs
  · right
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hF (fun i => X.score 0 t 0 i ω)
    obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 0 t 0 i
    unfold boxMax at hs
    rw [he] at hs
    exact ⟨i,hi,x,_,hx,hs.trans_le (le_add_of_nonneg_right (by positivity))⟩
  · left
    have hu : X.score 0 t 0 y ω ≤ X.boxMax 0 t F hF ω :=
      Finset.le_sup' (fun i => X.score 0 t 0 i ω) hy
    rw [neg_sub] at hs
    exact hs.trans_le (sub_le_sub le_rfl hu)

end TetrominoDeposition.Ages.Diagram.GapSetup
