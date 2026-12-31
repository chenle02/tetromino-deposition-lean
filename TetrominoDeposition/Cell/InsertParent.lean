/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MissedEnergy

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
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {F₀ : Ω → ℝ} {Y₀ : Ω × Ω → ℝ}

lemma insert_parent (hy : IdentDistrib Y₀ F₀ (P.prod P) P) (hh : H < z/q)
    (hr : 0 < R) (hp : 0 < π) (hd : 1 ≤ D₀) (hb : 0 < B) (hs : B ≤ 2*S)
    (hg : (P.prod P).real (gapEvent F₀ Y₀ H) ≤ R^(-(10000:ℝ))*π)
    {V : Ω → ℝ} (hv : MemLp V 2 P) (hV : ∀ ω, |V ω| ≤ 2*B)
    (hx : rampMoment P (rampTail b m z q ∘ F₀) z q π D₀ S) :
    let X := rampTail b m z q ∘ F₀
    let I := parentFlag P Y₀ b m z q
    |pairing P X V - pairing P X (I*V)|^2 ≤
      D₀*S^2*π*(64*D₀*R^(2*(-5000:ℝ))*S^2*π) := by
  intro X I
  obtain ⟨he,hc⟩ := missed_energy hy hh hr hp hd hb hs hg hv hV b m
  have hm := masked_pair hv hx.1 (parent_flag_values P Y₀ b m z q) he
  rw [hm,show (2:ℝ)*(-5000) = -10000 by norm_num]
  exact pairing_bound hx.1 he hx.2.2.2 hc

end Chord

end TetrominoDeposition.Cell
