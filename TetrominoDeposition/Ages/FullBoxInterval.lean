/-
Le Chen. One exceptional event at the full duration for both tilted scores. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RiseInterval
public import TetrominoDeposition.Ages.BoxTransfer
public import TetrominoDeposition.Ages.OneSite
public import TetrominoDeposition.Graphical.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r l H η δ ξ : ℝ} {N : ℕ} {i j : ℤ}

/-- The right endpoint controls the plus sign and the left controls the
minus sign. Both use the same event for the central scores. -/
lemma full_box_interval (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hl : 0 < l) (hH : 0 < H) (hN : 0 < N)
    (hp : X.OneSite r (u+l) (X.speed u + l*ξ) (65*(H/δ)) (3*δ))
    (hm : X.OneSite r (u-l) (X.speed u - l*ξ) (65*(H/δ)) (3*δ))
    (hb : 65*(H/δ) ≤ N*H) (a : ℝ) (hw : (j:ℝ)-i ≤ N*(H/l)) :
    X.law.real {ω | ∃ y ∈ Icc i j,
      3*(N*H) < X.score a r (u+l) y ω - r*(X.speed u + l*ξ) ∨
      3*(N*H) < X.score a r (u-l) y ω - r*(X.speed u - l*ξ)} ≤
    4*((N:ℝ)+1)/(N:ℝ)^2 + 4/(N:ℝ) + 6*δ := by
  let R := {ω | ∃ y ∈ Icc i j, r * X.speed u + N*H/2 < X.score a r u y ω}
  let E := fun x => {ω | X.score a r u x ω < r * X.speed u - N*H/2}
  let P := {ω | 65*(H/δ) < |X.score a r (u+l) j ω - r*(X.speed u + l*ξ)|}
  let M := {ω | 65*(H/δ) < |X.score a r (u-l) i ω - r*(X.speed u - l*ξ)|}
  have hE : X.law.real (E i ∪ E j) ≤ 4/(N:ℝ) := by
    have he := X.shortfall_endpoint h ht hr hH hN a
    exact (measureReal_union_le _ _).trans ((add_le_add (he i) (he j)).trans_eq (by ring))
  have hPM : X.law.real (P ∪ M) ≤ 6*δ := by
    have he := right_mem_Icc.mpr hr
    exact (measureReal_union_le _ _).trans
      ((add_le_add (hp r he a j) (hm r he a i)).trans_eq (by ring))
  have hex : X.law.real (R ∪ (E i ∪ E j) ∪ (P ∪ M)) ≤
      4*((N:ℝ)+1)/(N:ℝ)^2 + 4/(N:ℝ) + 6*δ :=
    (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (X.rise_interval h ht hl hH hN a hw) hE))
      hPM)
  refine le_trans ?_ hex
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [(depth_and_good X.clocks.1).2] with ω hn
  rintro ⟨y,hy,hy'⟩
  by_contra he
  simp only [R, E, P, M, mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at he
  have hplus := (abs_le.mp he.2.1).2.trans hb
  have hminus := (abs_le.mp he.2.2).2.trans hb
  have hz := box_transfer_scaled (X := X) (ξ := ξ) hn hl hw he.1.1 he.1.2.1 he.1.2.2
    (by linarith only [hplus]) (by linarith only [hminus]) y hy
  rcases hy' with h₁ | h₂
  · linarith only [h₁,hz.1]
  · linarith only [h₂,hz.2]

end TetrominoDeposition.Ages.Diagram
