/-
Le Chen. P:sh-chord. One normalized estimate before the choice of clock space. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Normalized
public import TetrominoDeposition.Sh.MarkReplace.Speed
public import TetrominoDeposition.Cell.PowerSavingClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring

open Graphical Cell MarkReplace

universe w

/-- The law on complete records fixes every constant. No marked model
with the required secants is assumed to exist. -/
theorem strict (hmean : MarkMeanTail.{0}) (hbias : MarkBiasBound.{0}) : ChordStrict.{w} := by
  intro μ _ hμ z ω
  by_cases laws : ∃ (ρ : Measure Film) (_ : IsProbabilityMeasure ρ),
      Inputs μ ρ frames labels ∧ ChordSecants (chordSpeed μ ρ frames labels) z ω
  · obtain ⟨ρ,_,hr,hg⟩ := laws
    obtain ⟨γ,U,C,hγ,hγ',hU,hC,hh⟩ := Saving.normalized hmean hbias hμ hr hg
    refine ⟨γ,U,C,hγ,hγ',hU,hC,?_⟩
    intro Ω _ P _ N M hm _ s hs u hu y
    let b := s * chordSpeed μ ρ frames labels u
    let t := chordTime μ s
    let X := fun ξ => chordScore μ N M s u y ξ - b
    have law := (gain_equiv hm hr t u y).comp
      (show Measurable (fun x : ℝ => (x-b)^4) by fun_prop)
    obtain ⟨hi,hb⟩ := hh s hs u hu y
    have hX : Integrable X P := (lineScore_mean hm y (initialWindow t) .output u).1.sub
      (integrable_const b)
    have hpow : Integrable (fun ξ => (X ξ)^4) P := law.integrable_iff.mpr hi
    have hpos : 0 ≤ C*s^(1/2-γ) := by have := zero_le_one.trans hs; positivity
    obtain ⟨hlp,hn⟩ := PowerSaving.root hX.aestronglyMeasurable hpos hpow
      (law.integral_eq.trans_le hb)
    have hv : chordSpeed μ P N M u = chordSpeed μ ρ frames labels u := by
      unfold chordSpeed
      rw [velocity_model hm hr]
    unfold ChordNorm
    rw [hv]
    change MemLp X 4 P ∧ eLpNorm X 4 P ≤ ENNReal.ofReal _
    exact ⟨hlp,(ENNReal.ofReal_toReal hlp.eLpNorm_ne_top).symm.trans_le
      (ENNReal.ofReal_le_ofReal hn)⟩
  · refine ⟨1/4,1,1,by norm_num,by norm_num,one_pos,one_pos,?_⟩
    intro Ω _ P _ N M hm hg
    obtain ⟨ρ,hp,hr,_⟩ := build_model hm
    have hv : chordSpeed μ P N M = chordSpeed μ ρ frames labels := by
      funext u
      unfold chordSpeed
      rw [velocity_model hm hr]
    rw [hv] at hg
    exact (laws ⟨ρ,hp,hr,hg⟩).elim

end TetrominoDeposition.Sh.Link.Centring
