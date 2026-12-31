/-
Le Chen. One strict chord gives a smaller fluctuation power. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ChordSavingFilm
public import TetrominoDeposition.Cell.ChordSavingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

universe v

theorem chordSaving : ChordSaving.{v} := by
  intro α hα z ω hz hw hw'
  by_cases laws : ∃ (ρ : Measure Film) (_ : IsProbabilityMeasure ρ),
      MarkedClocks α ρ frames flags ∧
      velocity ρ frames (marks ∘ flags) z - velocity ρ frames (marks ∘ flags) 0 ≤
        (α:ℝ)*(1-ω)*z
  · obtain ⟨ρ,_,hr,hg⟩ := laws
    obtain ⟨γ,C,hγ,hγ',hC,hh⟩ := ChordSaving.film hα hr hz hw hw' hg
    refine ⟨γ,C,hγ,hγ',hC,?_⟩
    intro Ω _ P _ N M hm g _ t ht u hu y X
    have hs := (gain_equiv hm hr t u y).comp
      (show Measurable (fun x : ℝ => (x-(t:ℝ)*velocity ρ frames (marks ∘ flags) u)^4) by fun_prop)
    have he : (fun x => (X x)^4) = (fun x : ℝ =>
        (x-(t:ℝ)*velocity ρ frames (marks ∘ flags) u)^4) ∘
          scoreFromZero N (marks ∘ M) .output u y t := by
      funext x
      change (scoreFromZero N (marks ∘ M) .output u y t x - (t:ℝ)*velocity P N (marks ∘ M) u)^4 = _
      rw [velocity_model hm hr]
      rfl
    obtain ⟨hi,hb⟩ := hh t ht u hu y
    rw [he]
    exact ⟨hs.integrable_iff.mpr hi,hs.integral_eq.trans_le hb⟩
  · refine ⟨1/4,1,by norm_num,by norm_num,one_pos,?_⟩
    intro Ω _ P _ N M hm g hg
    obtain ⟨ρ,hp,hr,_⟩ := build_model hm
    have hv : g = velocity ρ frames (marks ∘ flags) := velocity_model hm hr
    rw [hv] at hg
    exact (laws ⟨ρ,hp,hr,hg⟩).elim

end TetrominoDeposition.Cell
