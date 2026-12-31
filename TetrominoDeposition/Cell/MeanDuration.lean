/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.ObserveSite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

lemma slope_duration {f f' : ℝ → ℝ}
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x, 0 ≤ x → HasDerivWithinAt f (f' x) (Ici x) x)
    (hb : ∀ x, 0 ≤ x → f' x ≤ D)
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    f t - f s ≤ D * (t-s) := by
  let g x := f s + D*(x-s)
  have hg (x : ℝ) : HasDerivAt g D x := by
    simpa only [mul_one] using ((((hasDerivAt_id' x).sub_const s).const_mul D).const_add (f s))
  rw [sub_le_iff_le_add']
  exact image_le_of_deriv_right_le_deriv_boundary (f':=f') (B':=fun _ => D)
    (hc.mono (show Icc s t ⊆ Ici 0 from fun _ hx => hs.trans hx.1))
    (fun x hx => hd x (hs.trans hx.1)) (show f s ≤ g s by simp [g])
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).hasDerivWithinAt) (fun x hx => hb x (hs.trans hx.1))
    (show t ∈ Icc s t from ⟨hst,le_rfl⟩)

lemma site_duration (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hu : |u| ≤ U) (z : ℤ) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let m := readMean P N B u (fun f => f z)
    m t - m s ≤ gainBound α U * (t-s) := by
  have hf := site_readout z
  have hm := (scoreGenerator α ha Ω P N B h u {z} _ hf).1
  intro m
  refine slope_duration (f':=fun x => localGenerator α u {z} (fun G =>
    readMean P N B u G x) (fun f => f z)) hm.1 (fun x hx => (hm.2 x hx).2) ?_ hs hst
  intro x _
  have hg := generator_le (A:={z}) (u:=u) (F:=fun f => f z)
    (E:=fun G => readMean P N B u G x) (c:=gainBound α U) α
    (fun p _ => (mean_gain hf h ha u p x).2.trans (by unfold gainBound; gcongr))
  simpa only [Finset.card_singleton,Nat.cast_one,one_mul] using hg

end TetrominoDeposition.Cell
