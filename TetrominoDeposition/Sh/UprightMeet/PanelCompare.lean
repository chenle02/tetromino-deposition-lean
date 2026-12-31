/-
Le Chen. T:sh-order, I10i V.2. Comparison with the sum of free minima. Book, Chapter 20.
Adapts Shells.Selected.PanelCompare.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.PanelCost
public import TetrominoDeposition.Shells.Selected.PanelTest

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Shells.Diameter (slab meshLeft meshRight mesh_faces splice_restrict)
open Shells.Selected (panelTest panelFace panelFace_mono panelFace_finish panelFace_layer
  panelFace_right panelFace_zero panelFace_end)

variable {a r v w d : ℝ} {n : ℕ} {b : Fin n → ℤ} {X : AxisZ} {p : History}

def panelCosts (v a r w : ℝ) {n : ℕ} (b : Fin n → ℤ) (i : Fin n) (X : AxisZ) : Set ℝ :=
  {x | ∃ q, slab (a+i.val*r) r X q ∧ q.start ∈ siteWindow (b i) w ∧ x = cost v q}

lemma panel_limit (h : Cutting X) (hr : 0 < r)
    (hp : Passes v a (n*r) (panelTest a r w d b) X p) (i : Fin n) {u : ℝ}
    (hu : IsLeast (panelCosts v a r w b i X) u) :
    u ≤ cost v (p.restrict (panelFace a r n i) (panelFace a r n (i.val+1))) := by
  obtain ⟨hl,hg,hk⟩ := mesh_faces a hr rfl i.isLt
  let j := i.val
  have hw : p.Within (meshLeft a r j) (meshRight a r j) :=
    ⟨hp.1.2.1.trans_le hl,hg,hk.trans_eq hp.1.2.2.symm⟩
  have hf : panelFace a r n j = meshLeft a r j := ite_eq_left i.isLt
  have hs := panelFace_mono a hr n (Nat.le_succ j)
  rw [hf] at hs
  have hx := (splice_restrict h hp.1.1 (.inl rfl) (.inr (.inl rfl)) hw).1
  have hq : slab (a+i.val*r) r X (p.restrict (meshLeft a r j) (meshRight a r j)) := by
    rw [panelFace_finish] at hx ⊢
    exact hx
  rw [hf]
  refine le_trans (hu.2 (show cost v (p.restrict (meshLeft a r j) (meshRight a r j)) ∈
    panelCosts v a r w b i X from ⟨_,hq,hp.2.2 i,rfl⟩)) ?_
  exact panel_close h hp.1.1 (.inl rfl) (panelFace_layer _ _ _ _)
    (.inr (.inl rfl)) hw hs (panelFace_right _ _ _ _).1 (panelFace_right _ _ _ _).2 v

lemma panel_compare (h : Cutting X) (hr : 0 < r) (hn : 0 < n)
    (hp : Passes v a (n*r) (panelTest a r w d b) X p) {L : Fin n → ℝ}
    (hl : ∀ i, IsLeast (panelCosts v a r w b i X) (L i)) :
    ∑ i, L i ≤ d := by
  have h₀ := hp.1.2.1.trans (panelFace_zero a r hn).symm
  have h₁ := hp.1.2.2.trans (panelFace_end a r n).symm
  have he := panel_cost_sum h hp.1.1 (panelFace_mono a hr n) (panelFace_layer _ _ _) h₀ h₁ v
  rw [← Fin.sum_univ_eq_sum_range] at he
  exact (Finset.sum_le_sum fun i _ => panel_limit h hr hp i (hl i)).trans (he.trans_le hp.2.1)

end TetrominoDeposition.Sh.Upright.Trace.Meet
