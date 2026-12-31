/-
Le Chen. T:sh-order, I4b, following SQ1 Q5d. Power decay from the three record estimates.
The auxiliary bounds are stated in Sh/UprightSecants/Decay/PartsTarget.lean. Adapted from
Sh/Decay/FromParts.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.PartsTarget
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical

universe u

/-- Some clock space lives in Type u (as Secants.clocks_exist in the Q5 proof). -/
lemma clocks_exist : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ N : Ω → Counts, Clocks P N := by
  obtain ⟨S, hS, P, hP, N, _, hin⟩ := inputs_exist.{u} (Measure.dirac ((0, false) : Mark))
  exact ⟨S, hS, P, hP, N, hin.1⟩

/-- Two envelopes with the same g, L and cap agree at every real age at least one. -/
lemma envelope_unique {g : ℝ → ℝ} {L B h B' h' : Time → ℝ} {cap : ℝ}
    (hE : Upright.Scale.Envelope g L B h cap) (hE' : Upright.Scale.Envelope g L B' h' cap)
    {t : Time} (ht : 1 ≤ t) : h t = h' t := by
  obtain ⟨-, -, hB, hh⟩ := hE t ht
  obtain ⟨-, -, hB', hh'⟩ := hE' t ht
  have e : B t = B' t := hB.unique hB'
  rw [e] at hh
  exact hh.unique hh'

/-- **Q5d from its parts.** -/
theorem from_parts : FromParts.{u} := by
  intro hA hB hC hin h4 g L hgL
  obtain ⟨g', L', ν, hgL', hat, hga, hcp, δ, hδ, hδ1, hsc⟩ := h4
  obtain ⟨Ω, _, P, hP, N, hN⟩ := clocks_exist.{u}
  have eg : g' = g := (hgL' Ω P N hN).1.symm.trans (hgL Ω P N hN).1
  have eL : L' = L := funext fun t =>
    ((hgL' Ω P N hN).2 t).symm.trans ((hgL Ω P N hN).2 t)
  subst eg eL
  obtain ⟨δC, hδC, hno⟩ := hC hin
  refine ⟨min δ δC, lt_min hδ hδC, fun h₀ hh => ?_⟩
  obtain ⟨B', h', τ, C, c, ζ, hC0, hc0, hζ, hE', hR, hτ, hd⟩ :=
    hsc h₀ ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hS : Scaled.{u} g' L' ν h₀ B' h' :=
    ⟨hgL', hat, hga, hcp, ⟨hh.1, hh.2.trans ((min_le_left _ _).trans hδ1)⟩,
      τ, C, c, ζ, hC0, hc0, hζ, hE', hR, hτ, hd⟩
  have hnot : ∀ T : ℕ → Time, HitList L' B' h' T → ¬ LongLists h' T := fun T ht hl =>
    (hB hin g' L' ν h₀ B' h' hS T ht hl).elim fun r =>
      hno g' L' ν h₀ B' h' (hh.2.trans (min_le_right _ _)) hS r
  obtain ⟨σ, C', hσ, hC', hdec⟩ := hA hin g' L' ν h₀ B' h' hS hnot
  refine ⟨σ, C', hσ, hC', fun B h hE t ht => ?_⟩
  rw [envelope_unique hE hE' ht]
  exact hdec t ht

end TetrominoDeposition.Sh.UprightSecants.Decay
