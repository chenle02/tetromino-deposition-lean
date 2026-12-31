/-
Le Chen. Strict violations of the two score bounds. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PathTrim
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
namespace Path

variable {u b y W v L : ℝ} {p q : History} {X : AxisZ}

def Violates (v W L : ℝ) (p : History) : Prop :=
  L < p.centered v ∨ W ≤ |(p.displacement:ℝ)| ∧ -4*L < p.centered v

def Failure (v W L u y b : ℝ) (X : AxisZ) : Prop :=
  ∃ p, Segment u b y (3*W) X p ∧ Violates v W L p

lemma Violates.nonempty (h : Violates v W L p) (hp : p.Valid X none)
    (hv : 0 ≤ v) (hW : 4 ≤ W) (hL : 0 < L) : p.steps ≠ [] := by
  intro hn
  rcases h with h|⟨h,_⟩
  · have hd : 0 ≤ p.duration := sub_nonneg.mpr (Prod.Lex.monotone_fst _ _ hp.2.2.1)
    have hr : p.reward = 0 := by simp [History.reward,hn]
    rw [History.centered,hr,Int.cast_zero] at h
    exact h.not_ge ((sub_le_self _ (mul_nonneg hv hd)).trans hL.le)
  · have he : p.finish = p.start := by
      simp [History.finish,History.site,History.word,hn,Cell.tracedSites]
    rw [History.displacement,he,sub_self,Int.cast_zero,abs_zero] at h
    linarith

lemma Violates.mono (h : Violates v W L p) (he : q.displacement = p.displacement)
    (hs : p.centered v ≤ q.centered v) : Violates v W L q := by
  rcases h with h|⟨h,h'⟩
  · exact .inl (h.trans_le hs)
  · exact .inr ⟨by rwa [he],h'.trans_le hs⟩

lemma Violates.lower (h : Violates v W L p) (hL : 0 < L) : -4*L ≤ p.centered v := by
  rcases h with h|⟨_,h⟩
  · exact (show -4*L ≤ L by linarith).trans h.le
  · exact h.le

end Path

end TetrominoDeposition.Shells.Common
