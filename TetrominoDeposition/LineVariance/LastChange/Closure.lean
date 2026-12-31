/-
Le Chen. T:line-variance C10, L:jar-change (Chapter 13). Trace an optimal path back from the common
maximizing input until its colour last changed. The induction keeps the gained unit at the image of
the path site, before taking the enlarged maximum.
-/
module

public import TetrominoDeposition.LineVariance.LastChange.Words

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.LastChange

open Graphical EveryJar

namespace Path

variable {d p x u y v : ℤ} {W : List JarLetter} {z : JarLetter}

/-- Strengthen the conclusion to a gain at one specified image.
The existential witnesses are independent of the free mark. -/
def Lifted (d p : ℤ) (W : List JarLetter) (x u : ℤ) : Prop :=
  ∃ (A D : List JarLetter) (w : JarLetter) (b : Bool),
    W = A ++ D ∧
    (if b then w.2.2 = true ∧ ∃ U, A = U ++ [w] else ∃ V, D = w :: V) ∧
    (∃ i : ℤ, jarSearch (jarStart d p) W i ≠ ⊥ ∧ |i - w.1| ≤ 4) ∧
    SelectedGain.nearCut w.1 (state d p A).2 ∧
    ∀ e : Mark, ((u+1 : ℤ) : WithBot ℤ) ≤
      enlarged d p (block A D w b e) (jarImage (state d p W).2 x)

theorem finite_snoc (z : JarLetter) (h : jarSearch (jarStart d p) W x ≠ ⊥) :
    jarSearch (jarStart d p) (W ++ [z]) x ≠ ⊥ := by
  rw [search_snoc]
  exact ne_of_gt ((bot_lt_iff_ne_bot.mpr h).trans_le (spread_keeps _ _ _ _))

/-- Continue along a suffix of unchanged colour, keeping the old occurrence. -/
theorem extend (hn : JarNextCut) (hs : Step (state d p W).1 z.2 z.1 x u y v)
    (same : x ≤ (state d p W).2 ↔ y ≤ (state d p (W ++ [z])).2)
    (h : Lifted d p W x u) : Lifted d p (W ++ [z]) y v := by
  obtain ⟨A, D, w, b, rfl, side, ⟨i, hi, hw⟩, cut, gain⟩ := h
  refine ⟨A, D ++ [z], w, b, List.append_assoc _ _ _, ?_,
    ⟨i, finite_snoc z hi, hw⟩, cut, ?_⟩
  · split at side <;> rename_i hb
    · rwa [ite_eq_left hb]
    · obtain ⟨V, rfl⟩ := side
      rw [ite_eq_right hb]
      exact ⟨V ++ [z], rfl⟩
  · intro e
    rw [block_snoc, state_snoc]
    rw [state_snoc] at same
    exact carry hn hs same (gain e)

/-- At a colour change, choose this occurrence and the corresponding
side of it. The previous site remains in the terminal support. -/
theorem choose_turn (ho : JarOffsets) (hr : JarReward) (hc : CutChoice) (hn : JarNextCut)
    (hi : RaceImage) (hd : 1 ≤ d) (hu : (state d p W).1 x = (u : WithBot ℤ))
    (hs : Step (state d p W).1 z.2 z.1 x u y v)
    (turn : ¬ (x ≤ (state d p W).2 ↔ y ≤ (state d p (W ++ [z])).2)) :
    Lifted d p (W ++ [z]) y v := by
  have hb := at_image hi hd hu
  have hfin : jarSearch (jarStart d p) (W ++ [z]) x ≠ ⊥ := by
    apply finite_snoc
    rw [← scores, hu]
    exact WithBot.coe_ne_bot
  rw [state_snoc] at turn
  cases hs with
  | use hx hy hv ha =>
    obtain ⟨hnear, hcut, hgain⟩ := departure ho hr hc hn hx hy hv ha turn hb
    refine ⟨W, [z], z, false, rfl, ⟨[], rfl⟩, ⟨x, hfin, hnear⟩, hcut, ?_⟩
    intro e
    rw [departure_block, state_snoc]
    exact hgain
  | wait hx =>
    obtain ⟨he, hnear, hcut, hhole, hadj⟩ := wait_geometry ho hc hn hx turn
    refine ⟨W ++ [z], [], z, true, (List.append_nil _).symm, ⟨he, W, rfl⟩,
      ⟨x, hfin, hnear⟩, ?_, ?_⟩
    · rw [state_snoc]
      exact hcut
    intro e
    rw [wait_block, state_snoc]
    rw [hhole] at hb
    exact after_wait ho hr hc he e hadj (hb.trans (spread_keeps _ _ _ _))

/-- If the final colour differs from the starting colour, trace the
maximizer back until the last change. Only recurse across a step of
unchanged colour. Each recursive call still has both optimal scores. -/
theorem last_change (ho : JarOffsets) (hr : JarReward) (hc : CutChoice) (hn : JarNextCut)
    (hi : RaceImage) (hd : 1 ≤ d) {i t : ℤ} (hle : jarPoint i t ≤ jarStart d p)
    (hq : jarSearch (jarPoint i t) W y = (v : WithBot ℤ))
    (hp : (state d p W).1 y = (v : WithBot ℤ))
    (diff : ¬ (i ≤ 0 ↔ y ≤ (state d p W).2)) : Lifted d p W y v := by
  induction W using List.reverseRecOn generalizing y v with
  | nil =>
    have he : y = i := by
      by_contra h
      change jarPoint i t y = _ at hq
      simp [jarPoint, h] at hq
    exact False.elim (diff (by rw [he]; rfl))
  | append_singleton W z ih =>
    have hm : jarSearch (jarPoint i t) W ≤ (state d p W).1 := by
      rw [scores]
      exact search_mono W hle
    rw [search_snoc] at hq
    rw [state_snoc] at hp
    obtain ⟨x, u, hq', hp', hs⟩ := predecessor ho hr hm hq hp
    by_cases same : x ≤ (state d p W).2 ↔ y ≤ (state d p (W ++ [z])).2
    · exact extend hn hs same (ih hq' hp' (fun h => diff (h.trans same)))
    · exact choose_turn ho hr hc hn hi hd hp' hs same

/-- Forget the terminal site by taking the maximum of the enlarged board. -/
theorem finish (hm : JarWordGain) (h : Lifted d p W x (jarTop d p W)) :
    ∃ A D z b, Change d p W A D z b := by
  obtain ⟨A, D, z, b, hW, side, supp, cut, gain⟩ := h
  refine ⟨A, D, z, b, hW, side, supp, cut, ?_⟩
  intro e
  apply WithBot.coe_le_coe.mp
  exact (gain e).trans ((hm.1 (d+1) p
    (jarLineWord (jarStart d p, 0) (block A D z b e))).2 ⟨_, rfl⟩)

end Path

open TetrominoDeposition.LineVariance.LastChange.Path

/-- L:jar-change on words. Of the two optimal searches ending at x,
select the one whose starting colour differs from the colour at x. -/
theorem changeFromRules : ChangeFromRules := by
  intro ho hr hc hn hi hm d hd p W x hl hright
  have h₀ : jarPoint 0 0 ≤ jarStart d p := fun _ => le_max_left _ _
  have hd' : jarPoint d p ≤ jarStart d p := fun _ => le_max_right _ _
  have hp : (state d p W).1 x = (jarTop d p W : WithBot ℤ) := by
    rw [scores]
    exact le_antisymm ((hm.1 d p W).2 ⟨x, rfl⟩) (hl.ge.trans (search_mono W h₀ x))
  apply finish (x := x) hm
  by_cases left : x ≤ (state d p W).2
  · exact last_change ho hr hc hn hi hd hd' hright hp (by omega)
  · exact last_change ho hr hc hn hi hd h₀ hl hp (by omega)

end TetrominoDeposition.LineVariance.LastChange
