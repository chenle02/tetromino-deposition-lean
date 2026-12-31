/-
Le Chen. Deterministic halving until the cap is active. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerStep
public import TetrominoDeposition.Ages.SteerHalf
public import TetrominoDeposition.Ages.HorizonChoices
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a M H k K cap u θ r D w γ : ℝ} {i : ℕ} {P : SteerPlan a M H k K cap}

variable {T A c C : ℝ}

lemma steer_reach (P : SteerPlan a M H k K cap)
    (h : LineInput.{v}) (hk : X.KernelInput) (hn : X.NoiseInput H)
    (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M) (hf : X.Choices a cap k K)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hM : 0 < M) (hH : 0 < H)
    (hc : 0 < k) (hcap : cap ∈ Ioo (0:ℝ) a) (hu : |u| ≤ a)
    (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (had : X.Admissible u θ cap T A)
    (hr : r ∈ Icc 1 T) (i : ℕ) :
    X.Reach P u θ i r (X.budget u θ T A r) (X.localWidth u θ cap T A r) := by
  obtain ⟨n,hb⟩ := exists_nat_ge r
  induction n generalizing i r with
  | zero => simp only [Nat.cast_zero] at hb; linarith only [hb,hr.1]
  | succ n ih =>
    rw [Nat.cast_succ] at hb
    obtain ⟨hD,_,hg,_,hw,_⟩ := local_scales (θ := θ) hs hv hu hcap.1 had.1 hr
    have hp := zero_lt_one.trans_le hr.1
    rcases lt_or_eq_of_le hg.1.1.2 with hl|hl
    · obtain ⟨hp',hw',hD',hr'⟩ := steer_half hs hv hu ha.2 hcap hθ had.1 hr hl
      have ht := (hf u hu θ hθ T A had r hr).2 hl
      exact reach_step h hk hc hθ.1 hp.le hw (zero_lt_one.trans_le hD) hr' hw' hD'.le ht
        (ih ⟨hp',(half_lt_self hp).le.trans hr.2⟩ (i+1) (by linarith only [hp',hb]))
    rw [localWidth,hl]
    exact reach_end P hn hv ha.1 hM hH hc hcap.1 hu hθ.1 hp.le hD i

end Diagram

end TetrominoDeposition.Ages
