/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MeanTailLayer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace MeanTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F B : ℝ → ℝ} {X : Ω → ℝ} {L x m b A S q ε : ℝ}

lemma gap (hi : Integrable X P) (hL : 0 < L)
    (hj : Integrable (fun ω => (X ω-b)^4) P)
    (he : (∫ ω, (X ω-b)^4 ∂P) ≤ 2*L^4) :
    |(∫ ω, X ω ∂P)-b| ≤ 3*L := by
  have h := abs_integral_le_integral_abs (μ:=P) (f:=fun ω => X ω-b)
  rw [integral_sub hi (integrable_const b),integral_const,probReal_univ,one_smul] at h
  have hu (d : ℝ) : |d| ≤ L+d^4/L^3 := by
    rcases le_total |d| L with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    refine le_add_of_nonneg_of_le hL.le ((le_div_iff₀ (by positivity : 0 < L^3)).mpr ?_)
    calc
      _ ≤ |d| * |d|^3 := by gcongr
      _ = |d|^4 := by ring
      _ = d^4 := Even.pow_abs (by decide : Even 4) _
  have hc := integrable_const (μ:=P) L
  refine h.trans ((integral_mono (hi.sub (integrable_const b)).abs
    (hc.add (hj.div_const (L^3))) (fun ω => hu _)).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add hc (hj.div_const _),integral_const,probReal_univ,one_smul,integral_div]
  calc
    _ ≤ L+2*L^4/L^3 := by gcongr
    _ = _ := by field_simp; ring

lemma recenter (hi : Integrable X P) (hL : 0 < L)
    (hj : Integrable (fun ω => (X ω-b)^4) P)
    (he : (∫ ω, (X ω-b)^4 ∂P) ≤ 2*L^4) (hm : |m-b| ≤ 3*L) :
    Integrable (fun ω => (X ω-m)^4) P ∧
    (∫ ω, (X ω-m)^4 ∂P) ≤ (10*L)^4 := by
  have point (x y : ℝ) : (x-y)^4 ≤ 8*(x^4+y^4) := by
    linarith only [sq_nonneg (x^2-y^2),
      show 0 ≤ (x+y)^2*(2*(x^2+y^2)+(x-y)^2) by positivity]
  have hu (ω : Ω) : (X ω-m)^4 ≤ 8*((X ω-b)^4+(3*L)^4) := by
    calc
      _ = ((X ω-b)-(m-b))^4 := by ring
      _ ≤ _ := (point _ _).trans (by
        rw [← Even.pow_abs (by decide : Even 4) (m-b)]
        gcongr)
  have hc := integrable_const (μ:=P) ((3*L)^4)
  have hr := (hj.add hc).const_mul 8
  have hn : Integrable (fun ω => (X ω-m)^4) P := by
    refine hr.mono' ((hi.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 4)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (X ω-m)^4)]
    exact hu ω
  refine ⟨hn,(integral_mono hn hr hu).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hj hc,integral_const,probReal_univ,one_smul]
  linarith only [he,show 0 ≤ L^4 by positivity]

end MeanTail

end TetrominoDeposition.Cell
