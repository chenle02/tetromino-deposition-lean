/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.LocalWide
public import TetrominoDeposition.Shells.Diameter.SpliceCut
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {a l y d D W : ℝ} {p : History} {X : AxisZ}

lemma exit_face (h : Cutting X) (hp : p.Valid X none) {s : ℝ}
    (hquiet : ∀ z, ¬ Launch X s z) (hu : p.On none (before s)) (hv : p.On none (after s)) :
    p.site (after s) = p.site (before s) := by
  obtain ⟨hq,h₁,h₂⟩ := splice_restrict h hp hu.1 hv.1
    ⟨hu.2.1,(splice_before_lt_after s).le,hv.2.2⟩
  exact h₂.symm.trans ((splice_quiet hquiet hq).1.trans h₁)

/-- An excursion past the outer boundary is witnessed at a strictly
interior time, since the two deterministic faces are quiet. -/
lemma exit_site (h : Cutting X) (hp : slab a l X p)
    (h₁ : ∀ z, ¬ Launch X a z) (h₂ : ∀ z, ¬ Launch X (a+l) z)
    (hd : 0 < d) (hw : 0 < W) (hi : p.start ∈ siteWindow y ((D-d)*W))
    (hj : p.finish ∈ siteWindow y ((D-d)*W))
    (hex : ¬ p.Confined none (siteWindow y (D*W))) :
    ∃ c, p.On none c ∧ a < time c ∧ time c < a+l ∧
      D*W < |(p.site c : ℝ)-y| := by
  unfold History.Confined at hex
  push Not at hex
  obtain ⟨c,hc,he⟩ := hex
  have hk : D*W < |(p.site c : ℝ)-y| := lt_of_not_ge he
  change |(p.start:ℝ)-y| ≤ (D-d)*W at hi
  change |(p.finish:ℝ)-y| ≤ (D-d)*W at hj
  have hs : p.site c ≠ p.start := by
    intro h'
    rw [h'] at hk
    linarith [mul_pos hd hw]
  have ht : p.site c ≠ p.finish := by
    intro h'
    rw [h'] at hk
    linarith [mul_pos hd hw]
  have hu : p.On none (before a) := hp.2.1 ▸
    (show p.On none p.first from ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩)
  have hv : p.On none (after (a+l)) := hp.2.2 ▸
    (show p.On none p.last from ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩)
  have hf := (slab_on hp).mp hc
  refine ⟨c,hc,(show a ≤ time c from time_mono hf.2.1).lt_of_ne ?_,
    (show time c ≤ a+l from time_mono hf.2.2).lt_of_ne ?_,hk⟩
  · intro eq
    apply hs
    rw [splice_start h hp.1,hp.2.1]
    rcases hf.1 with h'|h'|h'
    · exact congrArg p.site (h'.trans (congrArg before eq.symm))
    · have hh := h'.trans (congrArg after eq.symm)
      rw [hh]
      exact exit_face h hp.1 h₁ hu (hh ▸ hc)
    exact (h'.1 rfl).elim
  intro eq
  apply ht
  rw [History.finish,hp.2.2]
  rcases hf.1 with h'|h'|h'
  · have hh := h'.trans (congrArg before eq)
    rw [hh]
    exact (exit_face h hp.1 h₂ (hh ▸ hc) hv).symm
  · exact congrArg p.site (h'.trans (congrArg after eq))
  exact (h'.1 rfl).elim

end TetrominoDeposition.Shells.Interior
