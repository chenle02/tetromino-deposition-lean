/-
Le Chen. Mean absolute fluctuation from the separation of two independent cuts. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.CutMedianWindow
public import TetrominoDeposition.Ages.CutMedianMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → ℝ} {D V m d ε : ℝ}

lemma cut_mean_dist (hi : Integrable f P) (q : ℝ) :
    (∫ ω, |f ω - ∫ v, f v ∂P| ∂P) ≤ 2*(∫ ω, |f ω-q| ∂P) := by
  let a := ∫ v, f v ∂P
  have hj : Integrable (fun ω => |f ω-q|) P := (hi.sub (integrable_const _)).abs
  have he := abs_integral_le_integral_abs (μ := P) (f := fun ω => f ω-q)
  rw [integral_sub hi (integrable_const q),integral_const,probReal_univ,one_smul,
    abs_sub_comm] at he
  have hb : (∫ ω, |f ω-a| ∂P) ≤ (∫ ω, |f ω-q| + |q-a| ∂P) :=
    integral_mono (hi.sub (integrable_const _)).abs
      (hj.add (integrable_const _)) (fun ω => abs_sub_le (f ω) q a)
  rw [integral_add hj (integrable_const _),integral_const,probReal_univ,one_smul] at hb
  rw [two_mul]
  exact hb.trans (add_le_add le_rfl he)

lemma cut_median (hi : Integrable f P) (hD : 0 < D) (hV : 0 < V)
    (hd : 0 < d) (he : 0 < ε) (hi' : Integrable (fun ω => (f ω-m)^2) P)
    (hv : (∫ ω,(f ω-m)^2 ∂P) ≤ (V*D)^2)
    (hp : ∀ a : ℝ, P.real {ω | a+d*D < f ω} * P.real {ω | f ω ≤ a} ≤ ε) :
    (∫ ω, |f ω - ∫ v, f v ∂P| ∂P) ≤ (2*d + 32*V*Real.sqrt ε)*D := by
  let B := V*D
  let s := Real.sqrt ε
  have hB := mul_pos hV hD
  have hs : 0 < s := Real.sqrt_pos.mpr he
  obtain ⟨q,hq,hcuts⟩ := cut_median_pick hB hi' hv
  obtain ⟨hu,hl⟩ := hcuts _ (mul_pos hB hs)
  have htail := cut_median_window hu hl hp
  have hprob : P.real {ω | d*D+B*s < |f ω-q|} ≤ 4*s^2 := by
    rw [show s^2 = ε from Real.sq_sqrt he.le]
    exact htail
  let g := fun ω => 2*(f ω-m)^2 + 8*B^2
  have hg : Integrable g P := (hi'.const_mul 2).add (integrable_const _)
  have hsq (ω : Ω) : |f ω-q|^2 ≤ g ω := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at h ⊢
    unfold g B
    linarith only [h,sq_nonneg (f ω+q-2*m)]
  have hg' : (∫ ω, g ω ∂P) ≤ 10*B^2 := by
    unfold g B
    rw [integral_add (hi'.const_mul 2) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    linarith only [hv]
  have hf : Integrable (fun ω => |f ω-q|) P := (hi.sub (integrable_const _)).abs
  have hm := cut_median_moment hf hg hsq hg' hB hs (by positivity : 0 ≤ d*D+B*s) hprob
  refine (cut_mean_dist hi q).trans ?_
  change _ ≤ (2*d + 32*V*s)*D
  unfold B at hm
  linarith only [hm,mul_pos hB hs]

end TetrominoDeposition.Ages.Diagram
