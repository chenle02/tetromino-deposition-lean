/-
Le Chen. I8c. Cancelling a common shift of all the left offers. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.PriceSum.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Price

open Graphical Upright Gaussian

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t : Time}

variable {A : Finset ℤ}

/-- Subtracting a constant moves the selected value by that constant,
even when there are several maximizers. -/
lemma adjust (hA : A.Nonempty) (f : ℤ → ℝ) (a : ℝ) (S : Profile ℝ) :
    offered A hA (fun i => f i - a) S = offered A hA f S - a := by
  simp only [offered,sub_eq_add_neg,← add_assoc,Finset.sup'_add]

lemma sq_shift {X : Ω → ℝ} (hi : Integrable X P)
    (hi₂ : Integrable (fun ω => X ω ^ 2) P) (a : ℝ) :
    (∫ ω, (X ω + a)^2 ∂P) =
      (∫ ω, X ω ^ 2 ∂P) + 2*a * (∫ ω, X ω ∂P) + a^2 := by
  simp_rw [show ∀ x : ℝ, (x+a)^2 = x^2 + 2*a*x + a^2 by intro x; ring]
  have hj : Integrable (fun ω => X ω ^ 2 + 2*a*X ω) P := hi₂.add (hi.const_mul (2*a))
  rw [integral_add hj (integrable_const _),
      integral_add hi₂ (hi.const_mul _),integral_const_mul,integral_const,
      probReal_univ,one_smul]

/-- The mean gap is the same at both endpoints because the singleton scores
have the same law. Thus the linear and constant terms cancel in the difference. -/
lemma endpoint {K : ℕ → ℝ} {C : ℝ} (hos : FlatProof.OscSq.{u} K C)
    (hn : Clocks P N) (hsp : Cell.SpatialMoments P (height N t) K)
    {m : ℕ} (hm : 1 ≤ m) (hA : A.Nonempty) (f : ℤ → ℝ)
    (hs : A ⊆ Finset.Icc (-(m:ℤ)) 0) :
    (∫ ω, flatGap N t A hA f m ω ^ 2 ∂P) -
      (∫ ω, flatGap N t A hA f 1 ω ^ 2 ∂P) ≤ 4*C*m := by
  let a := A.sup' hA f
  let g (i : ℤ) := f i - a
  have hg : A.sup' hA g = 0 := by
    change A.sup' hA (fun i => f i - a) = 0
    simp only [sub_eq_add_neg,← Finset.sup'_add]
    exact add_neg_cancel a
  let Z := flatGap N t A hA g
  have he (j : ℤ) (ω : Ω) : flatGap N t A hA f j ω = Z j ω + a := by
    change offered A hA f (height N t ω) - height N t ω j =
      offered A hA (fun i => f i - a) (height N t ω) - height N t ω j + a
    rw [adjust]
    ring
  have hme (i : ℤ) : AEMeasurable (fun ω => height N t ω i) P :=
    (height_int hn t i).aemeasurable
  have hi (i : ℤ) : Integrable (fun ω => Z i ω ^ 2) P :=
    FlatProof.all_offered_cut_sq_int hos P hsp hme hA g hm hs hg i
  have hz (i : ℤ) : Integrable (Z i) P := by
    have ha : AEMeasurable (Z i) P :=
      (FlatProof.offered_ae_of_prof_ae hme hA g).sub (hme i)
    exact ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).2 (hi i)).integrable one_le_two
  have heq : (∫ ω, Z m ω ∂P) = ∫ ω, Z 1 ω ∂P := by
    have hc : (fun ω => Z m ω + height N t ω m) = fun ω => Z 1 ω + height N t ω 1 := by
      funext ω
      change _ - height N t ω m + height N t ω m = _ - height N t ω 1 + height N t ω 1
      rw [sub_add_cancel,sub_add_cancel]
    have h := congrArg (fun X : Ω → ℝ => ∫ ω, X ω ∂P) hc
    change (∫ ω, Z m ω + height N t ω m ∂P) = ∫ ω, Z 1 ω + height N t ω 1 ∂P at h
    rw [integral_add (hz _) (height_int hn t (m:ℤ)),integral_add (hz 1) (height_int hn t 1),
      height_mean hn t (m:ℤ),height_mean hn t 1] at h
    exact add_right_cancel h
  have hb : (∫ ω, Z m ω ^ 2 ∂P) ≤ 2*(C*m + C*m) :=
    (FlatProof.offered_cut_sq_bound hos P hsp hme hA g hm hs hg
      (c := (m:ℤ)) ⟨by omega,le_rfl⟩).2
  have h0 : 0 ≤ ∫ ω, Z 1 ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  simp_rw [he]
  rw [sq_shift (hz _) (hi _),sq_shift (hz _) (hi _),heq]
  linarith only [hb,h0]

end TetrominoDeposition.Sh.UprightSpatial.Price
