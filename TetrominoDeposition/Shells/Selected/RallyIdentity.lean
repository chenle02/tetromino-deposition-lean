/-
Le Chen. Evaluate the singleton score by its two attained pieces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyRoute
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {X : AxisZ} {T : ℝ} {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ}
  {p : History} {x y : ℤ}

lemma centre_inside (hT : 0 < T) : centre T ∈ Icc (before 0) (after T) := by
  have hl : 0 < 0.45*T := by linarith
  have hr : 0.45*T < T := by linarith
  exact ⟨Prod.Lex.le_iff.mpr (.inl hl),Prod.Lex.le_iff.mpr (.inl hr)⟩

lemma score_identity (h : Cutting X) (hT : 0 < T) (hp : Chosen T site r true X p)
    (hx : p.start = x) (hy : p.site (centre T) = y) : ScoreIdentity T X x y := by
  have hp' := whole.mp (chosen_slab hp)
  obtain ⟨h₁,h₂⟩ := centre_inside hT
  have ha : IsLayer none (centre T) := .inl rfl
  have hw := within hp' h₁ le_rfl h₂
  obtain ⟨hl,hls,hlf,hr,hrs,_⟩ := splice_outer h hp' ha ha hw
  have he := splice_reward_cut h hp'.1 (show p.On none (centre T) from ⟨ha,hp'.2.1.trans_le h₁,
    h₂.trans hp'.2.2.ge⟩)
  have hscore : ((p.restrict p.first (centre T)).reward:ℝ) +
      (p.restrict (centre T) p.last).reward = p.reward := by rw [he,Int.cast_add]
  refine ⟨_,_,⟨⟨_,⟨hl,hls.trans hx,hlf.trans hy⟩,rfl⟩,?_⟩,⟨⟨_,hr,hrs.trans hy,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨q,⟨hq,hi,hj⟩,rfl⟩
    obtain ⟨hz,_⟩ := splice_two h hq hr (hj.trans (hrs.trans hy).symm)
    have hm := chosen_max hp (whole.mpr hz) (hi.trans hx.symm)
    rw [splice_join_reward] at hm
    exact Int.cast_le.mpr (by omega)
  · rintro _ ⟨q,hq,hi,rfl⟩
    obtain ⟨hz,_⟩ := splice_two h hl hq ((hlf.trans hy).trans hi.symm)
    have hm := chosen_max hp (whole.mpr hz) hls
    rw [splice_join_reward] at hm
    exact Int.cast_le.mpr (by omega)
  · rw [hscore]
    refine ⟨⟨p,chosen_slab hp,hx,rfl⟩,?_⟩
    rintro _ ⟨q,hq,hi,rfl⟩
    exact Int.cast_le.mpr (chosen_max hp hq (hi.trans hx.symm))

end Rally

end TetrominoDeposition.Shells.Selected
