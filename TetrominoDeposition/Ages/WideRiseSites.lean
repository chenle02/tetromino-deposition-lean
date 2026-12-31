/-
Le Chen. The rise square from the square at a single site. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.WideRiseCover
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u r w D : ℝ}

/-- Cover by single sites. This also gives integrability when no testing
interval has yet been fixed. -/
lemma rise_sq_sites (h : LineInput.{v}) (hw : 0 ≤ w)
    (hi : Integrable (fun ω => (max (X.score 0 r u 0 ω - r*X.speed u) 0)^2) X.law) :
    Integrable (fun ω => (X.rise u r w ω)^2) X.law ∧
      (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ (2*(⌈w⌉₊:ℝ)+1) *
        (∫ ω, (max (X.score 0 r u 0 ω - r*X.speed u) 0)^2 ∂X.law) := by
  let M := ⌈w⌉₊
  let x (k : ℕ) : ℤ := (k:ℤ) - M
  have hc (y : ℤ) (hy : |(y:ℝ)| ≤ w) :
      ∃ k ∈ Finset.range (2*M+1), ∃ z : ℤ, |(z:ℝ)| ≤ 0 ∧ y = z + x k := by
    have hM : |(y:ℝ)| ≤ (M:ℝ) := hy.trans (Nat.le_ceil w)
    have hlo : -(M:ℤ) ≤ y := by exact_mod_cast (abs_le.mp hM).1
    have hhi : y ≤ (M:ℤ) := by exact_mod_cast (abs_le.mp hM).2
    refine ⟨(y+M).toNat,Finset.mem_range.mpr ?_,0,by simp,?_⟩
    · omega
    · unfold x
      omega
  have hi' : Integrable (fun ω => (X.rise u r 0 ω)^2) X.law := by
    simpa only [rise_zero] using hi
  simpa [M,rise_zero] using rise_sq_cover h hw x hc hi'

lemma rise_sq_single (h : LineInput.{v}) (hw : 0 ≤ w)
    (hi : Integrable (fun ω => (max (X.score 0 r u 0 ω - r*X.speed u) 0)^2) X.law)
    (he : (∫ ω, (max (X.score 0 r u 0 ω - r*X.speed u) 0)^2 ∂X.law) ≤ D^2) :
    Integrable (fun ω => (X.rise u r w ω)^2) X.law ∧
      (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ (2*(⌈w⌉₊:ℝ)+1)*D^2 := by
  obtain ⟨hi',h'⟩ := rise_sq_sites h hw hi
  exact ⟨hi',h'.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩

lemma rise_sq_integrable (h : LineInput.{v}) (hw : 0 ≤ w) {a : ℝ} {y : ℤ}
    (hi : Integrable (fun ω => (X.score a r u y ω)^2) X.law) :
    Integrable (fun ω => (X.rise u r w ω)^2) X.law := by
  have hs := X.score_law h a r u y
  have hm := (memLp_two_iff_integrable_sq hs.aemeasurable_snd.aestronglyMeasurable).mpr
    (hs.sq.integrable_snd hi)
  have hc := (hm.sub (memLp_const (r*X.speed u))).sup (memLp_const 0)
  exact (rise_sq_sites h hw (X := X) (u := u) (r := r) hc.integrable_sq).1

end TetrominoDeposition.Ages.Diagram
