/-
Le Chen. A fixed list of output intervals has exponentially small probability of recovering
half the prescribed mean loss. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapBoxExpCut
public import TetrominoDeposition.Ages.GapBoxExpScale
public import TetrominoDeposition.Ages.GapBoxExpSum
public import TetrominoDeposition.Ages.GapBoxExpTail
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma box_exp (G : X.GapSetup ν cap) {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ {t : ℝ}, 1 ≤ t →
      ∀ (n : ℕ) (F : ℕ → Finset ℤ) (hF : ∀ j : ℕ, (F j).Nonempty),
      (∀ j < n, ∀ i ∈ F j, ∀ l ∈ F j, (i:ℝ)-l ≤ X.width 0 (1/8) cap t) →
      (∀ j < n, (∫ ω, (F j).sup' (hF j) (fun i => X.score 0 t 0 i ω) ∂X.law) ≤
        t*X.speed 0-c*X.envelope 0 (1/8) t) →
      X.law.real {ω | (n:ℝ)*(t*X.speed 0 - c/2*X.envelope 0 (1/8) t) ≤
        ∑ j ∈ Finset.range n, (F j).sup' (hF j)
          (fun i => X.score (((n-1-j:ℕ):ℝ)*t) t 0 i ω)} ≤ Real.exp (-d*n) := by
  obtain ⟨r,d,hr,hd,hstep⟩ := box_exp_moment.{v} G.hk (div_pos hc G.hK) (2*G.K)
  refine ⟨d,hd,?_⟩
  intro t ht n F hF hw hm
  let B := X.envelope 0 (1/8) t
  let a (j : ℕ) := ((n-1-j:ℕ):ℝ)*t
  let g (x : ℝ) := r*((x-t*X.speed 0)/(G.K*B)+(c/G.K)/2)
  have hg : Measurable g := measurable_const.mul
    (((measurable_id.sub measurable_const).div_const _).add measurable_const)
  let f := fun j ω => g (X.boxMax (a j) t (F j) (hF j) ω)
  have hi (j : ℕ) (hj : j < n) : Integrable (fun ω => Real.exp (f j ω)) X.law ∧
      (∫ ω, Real.exp (f j ω) ∂X.law) ≤ Real.exp (-d) := by
    have hI := G.box_max_integrable 0 t (F j) (hF j)
    have hM := box_exp_mean (a := t*X.speed 0) (c := c) hI (G.B_pos ht) G.hK (hm j hj)
    obtain ⟨h₁,h₂⟩ := hstep ((hI.sub (integrable_const _)).div_const _) hM
      (G.box_max_tail ht (F j) (hF j) (hw j hj))
    have he := (G.box_max_law (a j) t (F j) (hF j)).comp hg.exp
    exact ⟨he.integrable_iff.mpr h₁,he.integral_eq.trans_le h₂⟩
  refine (measureReal_mono ?_).trans
    (box_exp_sum hi (fun _ hj => G.box_cut (zero_le_one.trans ht) n F hF hg hj))
  intro ω hω
  exact box_exp_test (a := t*X.speed 0) (c := c) (G.B_pos ht) G.hK hr
    (fun j => X.boxMax (a j) t (F j) (hF j) ω) hω

end TetrominoDeposition.Ages.Diagram.GapSetup
