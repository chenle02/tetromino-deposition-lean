/-
Le Chen. A low suffix forces a shortfall or an exceptional prefix. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LowStopReads
public import TetrominoDeposition.Ages.LowPrefix
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {e s p u l ξ A B : ℝ} {y : ℤ} {T : Set Ω}

/-- The first stop sees only the suffix. The exceptional prefix is tested
at its deterministic centre for that stop. -/
lemma missed_low (h : LineInput.{v}) (hk : X.KernelInput)
    (he : s ≤ e) (hp : p ∈ Icc 0 s)
    (ht : X.Reads (X.future (e-p)) T) (hs : T ⊆ X.lowAt e u (A*B) y p)
    (hpre : X.law.real (X.prefixHigh (e-s) (s-p) u l B A (y+ξ*p)) ≤ 1/32) :
    X.law.real (T ∩ (X.lowAt e u (A*B/4) y s ∪ X.boxEvent e u l ξ B A s {y})ᶜ) ≤
      1/32 * X.law.real T := by
  have ha := sub_nonneg.mpr he
  have hl := sub_nonneg.mpr hp.2
  have hv := X.past_sees h ha hl (show e-s+(s-p) ≤ e-p by linarith)
  have hr := prefixHigh_reads hv hk ha hl u l B A (y+ξ*p)
  refine le_trans ?_ ((hr.indep ht (X.clock_cut h _).2.2).le.trans
    (mul_le_mul_of_nonneg_right hpre measureReal_nonneg))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω hT
  refine ⟨?_,hT.1⟩
  obtain ⟨x,q,hq,heq⟩ := score_cut hω.1 hω.2 ha hl hp.1 u y
  rw [show e-s+(s-p) = e-p by linarith] at hq
  rw [sub_add_cancel] at heq
  have hlow : X.score (e-p) p u y ω - p*X.speed u < -(A*B) := hs hT.1
  have hfull : -(A*B/4) ≤ X.score (e-s) s u y ω - s*X.speed u :=
    le_of_not_gt fun hg => hT.2 (Or.inl hg)
  have hpen : q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p| ≤ A*B :=
    le_of_not_gt fun hg => hT.2 (Or.inr ⟨p,hp,y,Finset.mem_singleton_self _,x,q,hq,hg⟩)
  refine ⟨x,?_⟩
  rw [← sub_sub]
  linarith only [hfull,hpen,hlow,hq.le_score hω.1 hω.2,heq]

end TetrominoDeposition.Ages.Diagram
