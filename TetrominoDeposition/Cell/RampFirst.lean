/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LiftRamp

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

def firstCost (D : ℝ) := 2*(3*Real.exp 8*D+75)

lemma first_cost (hD : 1 ≤ D) : 0 < firstCost D ∧ 4*firstCost D+48 ≤ rampCost D := by
  have hd := zero_lt_one.trans_le hD
  exact ⟨by unfold firstCost; positivity,(ramp_cost hD).2.2.2⟩

lemma first_ramp_change (hs : Selection P F b m z q r S) (hg : IdentDistrib G F P P)
    (hR : 1 ≤ R) (hD : 1 ≤ D) (hA : 1 ≤ A) (hY : 0 < Y) (hS : S ≤ R*Y)
    (hu : ∃ F' : Ω × Ω × Ω → ℝ, IdentDistrib F' F (P.prod (P.prod P)) P ∧
      (P.prod (P.prod P)).real {ω | F' ω+D*A*Y < max (F ω.1) (G ω.1)} ≤ R^(-(10500:ℝ))*r^(-q)) :
    let Φ := rampTail b m z q
    let f := Φ ∘ F
    let g := Φ ∘ G
    (∫ ω, |f ω-g ω| ∂P) = 2*((∫ ω, max (f ω) (g ω) ∂P)-(∫ ω, f ω ∂P)) ∧
    (∫ ω, |f ω-g ω| ∂P) ≤ firstCost D*A*Y*r^(-q) := by
  intro Φ f g
  obtain ⟨F',ht,he⟩ := hu
  have hj : MeasurePreserving Prod.fst (P.prod (P.prod P)) P := measurePreserving_fst
  have hd := zero_lt_one.trans_le hD
  have ha := zero_lt_one.trans_le hA
  have h₁ := ramp_pair_identity (hs.own.thin.square.integrable one_le_two)
    (hg.comp (ramp_meas b m z q))
  refine ⟨h₁,h₁.trans_le ?_⟩
  have h₂ := lifted_gain hs hg hj ht hR (by positivity) he
  have h₃ := ((tiny_damp hR hs.scale hS).1).trans (le_mul_of_one_le_left hY.le hA)
  dsimp only [comp_apply] at h₂ ⊢
  unfold firstCost
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ hs.price.le]

end Chord

end TetrominoDeposition.Cell
