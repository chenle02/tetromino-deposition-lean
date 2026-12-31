/-
Le Chen. T:rate-classification. The common fixed-count rate is zero precisely on the
exceptional jars. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.FullGainClosure
public import TetrominoDeposition.FiniteRing.RateClassification.Bounds

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing

theorem rateClassification.{u} : RateClassification.{u} := by
  intro L _ μ _ ha hp
  obtain ⟨σ,hn,hs,_⟩ := wordProjection.{u} L μ ha hp
  refine ⟨σ,hn,hs,⟨?_,?_⟩,fun he => (Rate.bound ha hp he hs).2⟩
  · intro h
    by_contra he
    obtain ⟨hpos,hle⟩ := Rate.bound ha hp he hs
    exact (hpos.trans_le hle).ne' h
  · rintro ⟨p,hp',hsupp⟩
    exact Rate.unique ha hs ((fullGain.{u} L ha.1).2 μ ha p hp' hsupp).2.1

end TetrominoDeposition.FiniteRing
