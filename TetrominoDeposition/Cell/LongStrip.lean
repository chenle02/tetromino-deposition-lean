/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LongWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {J W η ρ z₀ : ℝ}

lemma long_strip (hf : RangeFrame H v a b T R A r q L D h)
    (hw : rangeSlope v a b L h R w) (hl : tp T 960 ≤ (l:ℝ)) (hu : (l:ℝ) ≤ L)
    (he : e = pieceTolerance L (A*h) l) (hp : 1 ≤ p) (he' : p*e ≤ tp T 510)
    (hm : LongWindow P N M H v a T q) (t : Time) (X : ℝ) :
    P.real (stripHigh N M v t l w (R^8*D) (p*e) X)*p^2 ≤
      stripBudget R r q*((l:ℝ)/L)^2 := by
  have ho := hf.ord
  have hv := hf.convex
  have hsym := hf.even
  have hx := (one_le_tp hf.time (by norm_num : (0:ℝ) ≤ 960)).trans hl
  have hx' := zero_lt_one.trans_le hx
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA := zero_lt_one.trans_le ho.big
  have h₀ : tp T 480 ≤ e := by
    rw [he]
    exact long_tolerance hf.time hl hu (hf.length.trans hf.ceiling) hf.height ho.big
  have he₀ := (tp_pos hf.time _).trans_le h₀
  have he₁ : e ≤ A*h := he.symm ▸ tolerance_le (mul_pos hA hh) hx' hu
  obtain ⟨η,hη,hη',hw₁,hw₂⟩ := width_fraction ho hv hsym hw hh hf.widthLo hx' hu
    (hf.minSite.trans h₀) he₁
  have he₂ := le_mul_of_one_le_left he₀.le hp
  have hD := (one_le_div ((abs_nonneg w).trans_lt hw.1)).mpr (hf.minSite.trans h₀)
  have h₁ := strip_envelope ho hf.slope hw hη hx' hu
    (hD.trans (width_lower hv hsym hw.1 hx' he₀)) hf.widthLo hw₂
  have h₂ := strip_ratio hv hsym ho hw.1 hx hu hη hp hh hf.level he hf.equation h₁
  have h₃ := (envelope_controlled ho.valid hv hsym hw.1 hx).lower _ (he₀.trans_le he₂)
  have h₄ := long_strip_tail ho hf.time hp hf.level hη hη' (div_pos hx' (hx'.trans_le hu))
    ((div_le_one (hx'.trans_le hu)).mpr hu) he₀ he' h₃ h₂
  have h₅ := hw₁.trans (width_mono hv hsym hw.1 hx' he₀ le_rfl he₂)
  have hw₀ := zero_lt_one.trans_le hf.widthLo
  have hr := zero_lt_one.trans_le ho.period
  have hr' := zero_lt_one.trans_le hf.level
  have hd := zero_lt_one.trans_le hf.bigD
  refine le_trans (tile_strip (by positivity) ((mul_pos hη hw₀).trans_le h₅)
    (by positivity : 0 ≤ 2*(R^(-(12032:ℝ))*r^(-q)*η*((l:ℝ)/L)^2)) X ?_)
    (strip_total hη hη' ho.ratio hr' hw₀ hf.width h₅ q _)
  intro Y
  exact (mul_le_mul_of_nonneg_right
    (hm t l w _ hw.1 (hf.edge hw) hl (hu.trans hf.length) (h₀.trans he₂) he' Y)
    (sq_nonneg p)).trans h₄

end Chord

end TetrominoDeposition.Cell
