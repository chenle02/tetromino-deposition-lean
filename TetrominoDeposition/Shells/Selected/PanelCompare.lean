/-
Le Chen. Sum of free minima on closed panels along a passing path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PanelCost
public import TetrominoDeposition.Shells.Selected.PanelTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Diameter (slab meshLeft meshRight mesh_faces splice_restrict)

variable {a r v w d : ℝ} {n : ℕ} {b : Fin n → ℤ} {X : AxisZ} {p : History}

def panelPaths (a r w : ℝ) {n : ℕ} (b : Fin n → ℤ) (i : Fin n) (X : AxisZ) (p : History) :=
  slab (a+i.val*r) r X p ∧ p.start ∈ siteWindow (b i) w

lemma panel_limit (h : Cutting X) (hr : 0 < r)
    (hp : (panelTest a r w d b).passes v a (n*r) X p) (i : Fin n) {u : ℝ}
    (hu : LeastCost (panelPaths a r w b i X) v ↑u) :
    u ≤ (p.restrict (panelFace a r n i) (panelFace a r n (i.val+1))).cost v := by
  obtain ⟨hl,hg,hk⟩ := mesh_faces a hr rfl i.isLt
  let j := i.val
  have hw : p.Within (meshLeft a r j) (meshRight a r j) :=
    ⟨hp.1.2.1.trans_le hl,hg,hk.trans_eq hp.1.2.2.symm⟩
  have hf : panelFace a r n j = meshLeft a r j := ite_eq_left i.isLt
  have hs := (panelFace_mono a hr n (Nat.le_succ j))
  rw [hf] at hs
  have hd : panelPaths a r w b i X (p.restrict (meshLeft a r j) (meshRight a r j)) := by
    refine ⟨?_,hp.2.2 i⟩
    have hx := (splice_restrict h hp.1.1 (.inl rfl) (.inr (.inl rfl)) hw).1
    rw [panelFace_finish] at hx ⊢
    exact hx
  rcases hu with hh | ⟨q,hq,he,hm⟩
  · exact False.elim (hh.1 ⟨_,hd⟩)
  rw [WithTop.coe_eq_coe.mp he,hf]
  exact (hm _ hd).trans (panel_close h hp.1.1 (.inl rfl) (panelFace_layer _ _ _ _)
    (.inr (.inl rfl)) hw hs (panelFace_right _ _ _ _).1 (panelFace_right _ _ _ _).2 v)

lemma panel_compare (h : Cutting X) (hr : 0 < r) (hn : 0 < n)
    (hp : (panelTest a r w d b).passes v a (n*r) X p) {L : Fin n → ℝ}
    (hl : ∀ i, LeastCost (panelPaths a r w b i X) v ↑(L i)) :
    ∑ i, L i ≤ d := by
  have h₀ := hp.1.2.1.trans (panelFace_zero a r hn).symm
  have h₁ := hp.1.2.2.trans (panelFace_end a r n).symm
  have he := panel_cost_sum h hp.1.1 (panelFace_mono a hr n) (panelFace_layer _ _ _) h₀ h₁ v
  rw [← Fin.sum_univ_eq_sum_range] at he
  exact (Finset.sum_le_sum fun i _ => panel_limit h hr hp i (hl i)).trans (he.trans_le hp.2.1)

end TetrominoDeposition.Shells.Selected
