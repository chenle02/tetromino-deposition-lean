/- Le Chen. The two endpoint means and the hinge difference. -/
module

public import TetrominoDeposition.Sh.Spatial.Vacancy.Reader
public import TetrominoDeposition.Sh.VacancyLawsTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.AnchorMoment.Hole

open Graphical
open Sh.Vacancy (atAge meanBase generator integralOn base)
open Cell (initialWindow)
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s t : Time} {n : ℕ}


lemma free_int (hl : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (j : ℤ) :
    Integrable (fun ω => AnchorTest.free (N ω) t j) P := by
  obtain ⟨C,_,hc⟩ := hl.2.2.2.1.1 1 t
  have hw : (span (initialWindow t) : ℝ) ≤ t := by simp [span,initialWindow]
  have hm := (hc 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hN _ hw).1 j .output 0
  exact memLp_one_iff_integrable.mp (by simpa [AnchorTest.free] using hm.1)

def hinge (x : Counts) (t : Time) (n : ℕ) (a j : ℤ) :=
  max (AnchorTest.free x t j - AnchorTest.free x t n - a) 0

lemma hinge_eq (hl : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (n : ℕ) (a : ℤ) :
    (∫ ω, hinge (N ω) t n a (-1) ∂P) = anchorHinge P N t (n+1) a := by
  let f := fun X : AnchorField => max ((X 0 (initialWindow t)).2 .output 0 -
    (X (n+1) (initialWindow t)).2 .output 0 - a) 0
  have h := ((hl.2.2.2.2.1 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hN).1 (-1)).comp
    (show Measurable f by fun_prop)
  simpa [f,Function.comp_def,hinge,anchorHinge,anchorDiff,anchorScore,
    AnchorTest.free,anchorField,shift] using h.integral_eq

lemma max_mean (hl : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (n : ℕ) (a j : ℤ) :
    (∫ ω, max (AnchorTest.free (N ω) t j) (AnchorTest.free (N ω) t n + a) ∂P) =
      (∫ ω, hinge (N ω) t n a j ∂P) + ∫ ω, AnchorTest.free (N ω) t n + a ∂P := by
  have hc : Integrable (fun _ : Ω => (a:ℝ)) P := integrable_const _
  have ht := free_int hl hN t n
  have hh : Integrable (fun ω => hinge (N ω) t n a j) P :=
    (((free_int hl hN t j).sub ht).sub hc).pos_part
  have hsum : Integrable (fun ω => AnchorTest.free (N ω) t n + a) P := ht.add hc
  rw [← integral_add hh hsum]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [hinge,← max_add_add_right,zero_add]
  congr 1
  ring

lemma endpoints (H : Inputs.{u}) (hN : Clocks P N) (ht : 0 < t) (hn : 1 ≤ n) (a : ℤ) :
    meanBase P N t (point 0) (point n) 0 a - meanBase P N t (point 0) (point n) t a =
      anchorPriceGain P N t n a := by
  have he : Sh.Vacancy.left (point 0) = point (-1) := by
    simp [Sh.Vacancy.left,point]
  have e (d : ℝ) (j : ℤ) (hd : ∀ x, good x →
      base (atAge x t (point 0) (point n) d) a =
        max (Sh.Vacancy.maximum x t (point j)) (Sh.Vacancy.maximum x t (point n) + a)) :
      meanBase P N t (point 0) (point n) d a =
        (∫ ω, hinge (N ω) t n a j ∂P) + ∫ ω, AnchorTest.free (N ω) t n + a ∂P := by
    rw [← max_mean H.layer hN]
    apply integral_congr_ae
    filter_upwards [H.layer.1.2 Ω P N hN] with ω hx
    rw [hd _ hx.1,read_max H.paths hx.1,read_max H.paths hx.1]
  rw [e 0 (-1) (fun x hx => by
        simpa only [atAge,Real.toNNReal_zero,he] using Sh.Vacancy.start_value hx t (separate hn) (a:ℝ)),
      e t 0 (fun x hx => by
        simpa only [atAge,Real.toNNReal_coe] using
          Sh.Vacancy.end_value hx ht (point 0) (point n) (a:ℝ)),
      add_sub_add_right_eq_sub,hinge_eq H.layer hN]
  rfl

end TetrominoDeposition.Sh.AnchorMoment.Hole
