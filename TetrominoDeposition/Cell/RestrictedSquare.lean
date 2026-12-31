/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailSource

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

structure Thin (P : Measure Ω) (F : Ω → ℝ) (π q S : ℝ) : Prop where
  square : MemLp F 2 P
  bound : ∀ E : Set Ω, (∫ ω in E, F ω^2 ∂P) ≤ 12*S^2*effectiveMass π q (P.real E)

omit [IsProbabilityMeasure P] in
lemma shift_median (hm : isMedian P F m) (c : ℝ) :
    isMedian P (fun ω => F ω-c) (m-c) := by
  simpa only [isMedian,sub_le_sub_iff_right] using hm

lemma score_moment (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (ht : 1 ≤ X) (hq : 8 ≤ q)
    (hr : 1 ≤ r) (hf : AEMeasurable F P) (hm : isMedian P F m)
    (hu : admits P (fun ω => F ω-c) H v a w X q) :
    |m-c| ≤ 2*heightScale H v a w X 1 ∧
      Thin P (fun ω => F ω-m) (r^(-q)) q (heightScale H v a w X r) := by
  have h := smallSetMoment H hH v hv he a w X q ((abs_nonneg _).trans_lt hw)
    hw ht hq Ω P _ (hf.sub aemeasurable_const) hu
  obtain ⟨h₁,h₂,h₃⟩ := h.2 (m-c) (Or.inr (shift_median hm c))
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right] at h₂ h₃
  exact ⟨h₁,(memLp_two_iff_integrable_sq
    (hf.sub aemeasurable_const).aestronglyMeasurable).mpr h₂,h₃ r hr⟩

lemma TailSource.thin (hs : TailSource P F m q r S) :
    Thin P (fun ω => F ω-m) (r^(-q)) q S := by
  obtain ⟨H,v,a,w,s,c,hH,hv,hf,hw,ht,hq,hr,rfl,h₁⟩ := hs.context
  exact (score_moment hH hv hf hw ht hq hr hs.meas hs.median h₁).2

end Chord

end TetrominoDeposition.Cell
