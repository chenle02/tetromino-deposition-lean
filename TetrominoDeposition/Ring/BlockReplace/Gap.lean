/-
Le Chen. A fourth moment from the uniform comparison. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.BlockReplace.Compare
public import TetrominoDeposition.Ring.BlockReplace.Bounds
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Ring.BlockReplace

open Passages

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma fourth_of_domination {G R D : Ω → ℝ} {M : ℝ}
    (hr : MemLp R 4 P) (hR : lpNorm R 4 P ≤ M)
    (hd : MemLp D 4 P) (hD : lpNorm D 4 P ≤ M)
    (hg : AEStronglyMeasurable G P) (hb : ∀ᵐ ω ∂P, ‖G ω‖ ≤ (R + D) ω) :
    MemLp G 4 P ∧ lpNorm G 4 P ≤ 2*M := by
  refine ⟨(hr.add hd).mono' hg hb,?_⟩
  calc
    lpNorm G 4 P ≤ lpNorm (R + D) 4 P :=
      ENNReal.toReal_mono (hr.add hd).eLpNorm_ne_top (eLpNorm_mono_ae_real hg hb)
    _ ≤ lpNorm R 4 P + lpNorm D 4 P := lpNorm_add_le hr (by norm_num)
    _ ≤ 2*M := (add_le_add hR hD).trans_eq (two_mul _).symm

/-- The gap only uses marginal fourth norms. The prefix and suffix can
be coupled to the block in an arbitrary way. -/
lemma gap_fourth (z : Option (ZMod L)) (c : ℝ)
    {a w u : Ω → List (Letter L)} {M : ℝ}
    (ma : Measurable a) (mw : Measurable w) (mu : Measurable u)
    (hw : ∀ᵐ ω ∂P, Fits (w ω)) (hu : ∀ᵐ ω ∂P, Fits (u ω)) :
    let R := fun ω => flatRange (a ω)
    let D := fun ω => cost (w ω) c
    MemLp R 4 P → lpNorm R 4 P ≤ M → MemLp D 4 P → lpNorm D 4 P ≤ M →
    let F := fun ω => BlockReplace.height z (a ω) (w ω) (u ω)
    let Q := fun ω => proxy z c (a ω) (u ω)
    MemLp (F - Q) 4 P ∧ lpNorm (F - Q) 4 P ≤ 2*M := by
  intro R D hr hR hd hD F Q
  have mq : Measurable Q := by
    simpa only [comp_def,Q] using (proxy_meas z c).comp (ma.prodMk mu)
  have mf : Measurable F := height_meas z ma mw mu
  have hg : AEStronglyMeasurable (F - Q) P := mf.aestronglyMeasurable.sub mq.aestronglyMeasurable
  have hb : ∀ᵐ ω ∂P, ‖(F - Q) ω‖ ≤ (R + D) ω := by
    apply (hw.and hu).mono
    intro ω hω
    exact (Real.norm_eq_abs ((F - Q) ω)).trans_le
      (gap_bound (w := w ω) (u := u ω) z c (a ω) hω.1 hω.2)
  exact fourth_of_domination (G := F - Q) (R := R) (D := D) hr hR hd hD hg hb

/-- Subtract two gaps to cancel the common comparison. -/
lemma replace_fourth {F G Q : Ω → ℝ} {M : ℝ}
    (hf : MemLp (F - Q) 4 P) (hF : lpNorm (F - Q) 4 P ≤ 2*M)
    (hg : MemLp (G - Q) 4 P) (hG : lpNorm (G - Q) 4 P ≤ 2*M) :
    MemLp (F - G) 4 P ∧ lpNorm (F - G) 4 P ≤ 4*M := by
  rw [← sub_sub_sub_cancel_right F G Q]
  refine ⟨hf.sub hg,(lpNorm_sub_le hf (by norm_num)).trans ?_⟩
  linarith only [hF,hG]

end TetrominoDeposition.Ring.BlockReplace
