/-
Le Chen. Laplace bounds for one column and the negative maximum. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.Laplace
public import TetrominoDeposition.Ring.Walk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {Z : Ω → ℕ → Letter L}

def peak (p : Surface L) : ℝ := Finset.univ.sup' Finset.univ_nonempty p

lemma le_peak (p : Surface L) (x : ZMod L) : p x ≤ peak p :=
  Finset.le_sup' p (Finset.mem_univ x)

lemma peak_attained (p : Surface L) : ∃ x, peak p = p x := by
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  exact ⟨x,hx⟩

lemma peak_upper {w : List (Letter L)} (hw : Fits w) (p : Surface L) :
    peak (run w p) ≤ peak p + peak (run w 0) := by
  obtain ⟨x,hx⟩ := peak_attained (run w p)
  rw [hx,add_comm]
  refine (run_compare hw p 0 (peak p) ?_ x).trans (add_le_add (le_peak _ _) le_rfl)
  intro z
  simpa using le_peak p z

/-- A single maximizing predecessor of the flat suffix works
simultaneously for every profile p at the cut. -/
lemma column_lower {w : List (Letter L)} (hw : Fits w) (y : ZMod L) :
    ∃ x, ∀ p : Surface L, p x + run w 0 y ≤ run w p y := by
  obtain ⟨⟨u,x,q⟩,hu,he⟩ := (paths_top hw 0 y.val).1
  simp only [Pi.zero_apply,zero_add,Int.cast_natCast,ZMod.natCast_zmod_val] at he
  refine ⟨(x : ZMod L),fun p => ?_⟩
  have hb := (paths_top hw p y.val).2 (mem_image_of_mem _ hu)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at hb
  rw [← he]
  exact hb

omit [IsProbabilityMeasure P] in
lemma peak_submul (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (θ : ℝ) (hθ : θ < 0) :
    Submultiplicative (fun n => mgf (fun ω => -peak (height (Z ω) n)) P θ) := by
  apply laplace_submul ha h (fun p => -peak p) θ hθ
  intro m w hw
  refine ⟨fun p => -peak p,fun p => ?_,rfl⟩
  simpa only [neg_add] using neg_le_neg (peak_upper hw p)

lemma column_submul (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (y : ZMod L) (θ : ℝ) (hθ : θ < 0) :
    Submultiplicative (fun n => mgf (fun ω => height (Z ω) n y) P θ) := by
  apply laplace_submul ha h (fun p => p y) θ hθ
  intro m w hw
  obtain ⟨x,hx⟩ := column_lower hw y
  refine ⟨fun p => p x,hx,?_⟩
  have hr := (statistics_fixed (wordDynamics ha.1) ha h m).2.1
  have he (z : ZMod L) : IdentDistrib (fun ω => height (Z ω) m z)
      (fun ω => height (Z ω) m 0) P P := by
    simpa only [comp_def,rotate,zero_add] using (hr z).comp (measurable_pi_apply 0)
  rw [← laplace_eq h,← laplace_eq h]
  exact (((he x).trans (he y).symm).comp (u := fun t => Real.exp (θ * t))
    ((measurable_const.mul measurable_id).exp)).integral_eq

end TetrominoDeposition.Ring
