/-
Le Chen. T:sh-order, I4b, following SQ1 Q5. S3 of P:sh-bar-contact. Use I1, I2, I3a, I3b
and I4a. The power decay comes from the record argument. Book, Chapter 20, following. Proof
only; the target is Sh/UprightScalesTarget.lean. Adapted from Sh/Secants/Assembly.lean for the
upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Power
public import TetrominoDeposition.Sh.UprightSecants.Gaps
public import TetrominoDeposition.Graphical.Inputs
public import TetrominoDeposition.Sh.AnchorProof
public import TetrominoDeposition.Sh.UprightSecants.Lower
public import TetrominoDeposition.Sh.UprightSecants.Decay.Mad
public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Closure
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.UprightSecants

open Graphical

universe u

/-- Every common speed and deviation agree with the ones supplied by I4a. -/
theorem secants (hi : UprightScales.Inputs.{u}) (h4 : UprightEnvelope.{u})
    (hd : Decay.PowerDecay.{u}) : UprightSecants.{u} := by
  intro g L hgL
  obtain ⟨f, M, _, hfM, -, -, -, δ, hδ, hδ1, hsc⟩ := h4
  obtain ⟨Ω, _, P, hP, N, hN⟩ := Decay.clocks_exist.{u}
  have ef : f = g := (hfM Ω P N hN).1.symm.trans (hgL Ω P N hN).1
  have eM : M = L := funext fun t =>
    ((hfM Ω P N hN).2 t).symm.trans ((hgL Ω P N hN).2 t)
  subst f M
  obtain ⟨g1,hg1⟩ := UprightScales.speed_laws hi
  obtain ⟨a, β, D, _, g3, ha, hβ, hD, -, hg3, hsh, -⟩ := hi.2.2.2.2
  have e1 : g = g1 := (hgL Ω P N hN).1.symm.trans (hg1 Ω P N hN).1
  have e3 : g = g3 := (hgL Ω P N hN).1.symm.trans (hg3 Ω P N hN).1
  subst e1 e3
  have hev : ∀ u : ℝ, g (-u) = g u := (hg1 Ω P N hN).2.2.2.2.1
  obtain ⟨δ', hδ', hdec⟩ := hd g L hgL
  have hpos : 0 < min δ δ' := lt_min hδ hδ'
  have hpow : ∀ h₀ ∈ Ioc 0 (min δ δ'), (∃ B h : Time → ℝ, Upright.Scale.Envelope g L B h h₀) ∧
      ∃ σ q C c : ℝ, 0 < σ ∧ 1 < q ∧ 0 < C ∧ 0 < c ∧
        (∀ B h : Time → ℝ, Upright.Scale.Envelope g L B h h₀ →
          ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ)) ∧
        ∀ b : ℝ, |b| ≤ h₀ → c * |b| ^ q ≤ g b - g 0 := by
    intro h₀ hh
    obtain ⟨B, h, _, _, _, _, -, -, -, hE, -⟩ := hsc h₀ ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
    obtain ⟨σ, C, hσ, hC, hdk⟩ := hdec h₀ ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
    have h₀1 : h₀ ≤ 1 := hh.2.trans ((min_le_left _ _).trans hδ1)
    obtain ⟨q, c, hq, hc, hp⟩ := power_of_decay hE h₀1 hσ hC (hdk B h hE) hev
    exact ⟨⟨B, h, hE⟩, σ, q, C, c, hσ, hq, hC, hc, hdk, hp⟩
  refine ⟨⟨min δ δ', hpos, (min_le_left _ _).trans hδ1, fun cap hcap =>
    (hpow cap hcap).2⟩, ?_⟩
  obtain ⟨-, _, _, _, c, -, -, -, hc, -, hp⟩ := hpow (min δ δ') ⟨hpos, le_rfl⟩
  exact gaps_of_power hsh ha hβ hD hpos hc hp

end TetrominoDeposition.Sh.UprightSecants

namespace TetrominoDeposition.Sh

open UprightSecants

/-- S3 of P:sh-bar-contact. The secant gaps and the decay hold for the same speed. -/
theorem uprightSecantsFromEnvelope.{u} : UprightSecantsFromEnvelope.{u} := by
  intro h₁ h₂ h₃a h₃b h₄
  have hi : UprightScales.Inputs.{u} := ⟨anchorLayer,h₁,h₂,h₃a,h₃b⟩
  exact secants hi h₄ (Decay.from_parts Decay.hits Decay.runs Decay.noRow
    ⟨hi,lower h₁⟩ h₄)

end TetrominoDeposition.Sh
