/-
Le Chen. Place the comparison panels on an available side of the cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Frame
public import TetrominoDeposition.Shells.Diameter.PowerBounds
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

def assemble (S : Scales) (v a M s d J K u : ℝ) (c : Layer) : Frame :=
  ⟨S,v,a,s*M,s,c,u,panelLength M d s,numPanels M d,K,radius S M d s,
    M^d*S.W s,M^(eta S d),M^(J+4)⟩

private lemma faces {a b : ℝ} {c : Layer} (ha : a ≤ time c) (hb : time c ≤ b) :
    c ∈ Icc (before a) (after b) := by
  constructor
  · rcases ha.eq_or_lt with h|h
    · exact Prod.Lex.le_iff.mpr (.inr ⟨h,show (0:Fin 3) ≤ (ofLex c).2 by omega⟩)
    · exact Prod.Lex.le_iff.mpr (.inl h)
  · rcases hb.eq_or_lt with h|h
    · exact Prod.Lex.le_iff.mpr (.inr ⟨h,show (ofLex c).2 ≤ (2:Fin 3) by omega⟩)
    · exact Prod.Lex.le_iff.mpr (.inl h)

lemma assemble_window {a T p : ℝ} {c : Layer} (hc : c ∈ Icc (before a) (after (a+T)))
    (hp : 0 ≤ p) (h : p ≤ T/2) :
    ∃ u, a ≤ u ∧ u+p ≤ a+T ∧ c ∈ Icc (before u) (after (u+p)) := by
  have ha : a ≤ time c := Prod.Lex.monotone_fst _ _ hc.1
  have hb : time c ≤ a+T := Prod.Lex.monotone_fst _ _ hc.2
  by_cases he : time c + p ≤ a+T
  · exact ⟨time c,ha,he,faces le_rfl (le_add_of_nonneg_right hp)⟩
  · exact ⟨time c - p,by linarith,by linarith,faces (by linarith) (by linarith)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {M s d J Z : ℝ}

lemma assemble_ready (D : Data Ω) (hM : 3 ≤ M) (hs : D.S.t₀ ≤ s)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hJ : 1 ≤ J) (hZ : 1 ≤ Z)
    (hP : PowerBounds D.S M d s Z) (a K : ℝ) (c : Layer)
    (hc : c ∈ Icc (before a) (after (a+s*M))) (hl : IsLayer none c) :
    ∃ u, (assemble D.S D.v a M s d J K u c).Ready := by
  have hs' := zero_lt_one.trans_le (D.physical.t₀_ge.trans hs)
  have ht := hs'.trans_le hP.long
  have hW := power_width_pos D.physical ht
  obtain ⟨u,hleft,hright,hcut⟩ := assemble_window hc
    (mul_nonneg (Nat.cast_nonneg _) ht.le) hP.span
  refine ⟨u,hs',hP.long,hP.one,D.physical.pos s hs',hW,?_,hP.small,hP.slack,
    hP.range_le,hP.cost_le,hleft,hright,hcut,hl,?_⟩
  · have hz : 2 ≤ 2*Z := by linarith
    exact (mul_le_mul_of_nonneg_right hz hW.le).trans hP.wide
  · have hm : 1 ≤ M := by linarith
    have he : d ≤ J+4 := by linarith only [hJ,hd.2.trans_le (min_le_right _ _)]
    exact (Real.one_le_rpow hm hd.1.le).trans (Real.rpow_le_rpow_of_exponent_le hm he)

end TetrominoDeposition.Shells.Diameter
