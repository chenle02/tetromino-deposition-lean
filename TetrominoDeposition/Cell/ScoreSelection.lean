/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampSetup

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

lemma score_selection (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (ht : 1 ≤ X) (hq : 100 ≤ q)
    (hA : 1 ≤ A) (hD : 0 < D) (ht' : 3*A*(4+2*D) ≤ X^H.δ)
    (hf : AEMeasurable F P) (hm : isMedian P F m)
    (hu : admits P (fun ω => F ω-c) H v a w X q)
    (h₁ : heightScale H v a w X 1 ≤ longScale H.δ X)
    (hl : losesMedian P F m q A (envelope H v a w X))
    (hc : ∀ x : ℝ, 0 < x → P.real {ω | x < |F ω-c|} ≤ (D*longScale H.δ X/x)^(4*q)) :
    ∃ (b : Bool) (z r : ℝ),
      let S := heightScale H v a w X r
      Relevant H v a w X r ∧ TailSource P F m q r S ∧
        rampLevel P F (envelope H v a w X) b m z q r A (Real.exp 8) S := by
  have hq' : 8 ≤ q := by linarith
  have hb := (score_moment hH hv he hw ht hq' (r:=1) le_rfl hf hm hu).1
  have hL := zero_lt_one.trans_le (long_one hH.hδ ht)
  have h₂ := ceiling_law (m:=m) (by linarith : 0 < q) hD hL
    (hb.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))) hc
  obtain ⟨b,z,r,hr,h₃⟩ := tail_fact hH hv he hw ht hq' hA ht' h₁ hl h₂
  exact ⟨b,z,r,hr,⟨hf,hm,H,v,a,w,X,c,hH,hv,he,hw,ht,hq',hr.2.2.1,rfl,hu⟩,h₃⟩

end Chord

end TetrominoDeposition.Cell
