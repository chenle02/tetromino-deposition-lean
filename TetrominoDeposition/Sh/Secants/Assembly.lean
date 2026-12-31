/-
Le Chen. T:sh-order. S3 of P:sh-scales from Q1, Q3, Q4 and the decay of the
admissible slope (first half of E:sh-scales-4, D), the input AnchorDecay of Q5d
(Sh/AnchorDecayTarget.lean). Book, Chapter 20. Proof only; the target is
Sh/AnchorSecantsTarget.lean.
-/
module

public import TetrominoDeposition.Sh.Secants.Power
public import TetrominoDeposition.Sh.Secants.Gaps
public import TetrominoDeposition.Graphical.Inputs
public import TetrominoDeposition.Sh.AnchorDecayTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Secants

open Graphical

universe u

/-- Some clock space lives in Type u, so the speed functions of Q1, Q3 and Q4 agree. -/
lemma clocks_exist : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ N : Ω → Counts, Clocks P N := by
  obtain ⟨S, hS, P, hP, N, _, hin⟩ := inputs_exist.{u} (Measure.dirac ((0, false) : Mark))
  exact ⟨S, hS, P, hP, N, hin.1⟩

/-- **S3 of P:sh-scales**, given E1 (Q1), E3 (Q3), S1–S2 (Q4) and the decay. -/
theorem anchor_secants (h1 : AnchorGrowth.{u}) (h3 : AnchorStrict.{u})
    (h4 : AnchorScales.{u}) (hd : AnchorDecay.{u}) : AnchorSecants.{u} := by
  obtain ⟨g, L, _, hgL, -, -, -, δ, hδ, hδ1, hsc⟩ := h4
  obtain ⟨Ω, _, P, hP, N, hN⟩ := clocks_exist.{u}
  obtain ⟨-, ⟨g1, hg1⟩, -⟩ := h1
  obtain ⟨-, ⟨a, β, D, _, g3, ha, hβ, hD, -, hg3, hsh, -⟩⟩ := h3
  have e1 : g = g1 := (hgL Ω P N hN).1.symm.trans (hg1 Ω P N hN).1
  have e3 : g = g3 := (hgL Ω P N hN).1.symm.trans (hg3 Ω P N hN).1
  subst e1 e3
  have hev : ∀ u : ℝ, g (-u) = g u := (hg1 Ω P N hN).2.2.2.2.1
  obtain ⟨δ', hδ', hdec⟩ := hd g L hgL
  have hpos : 0 < min δ δ' := lt_min hδ hδ'
  have hpow : ∀ h₀ ∈ Ioc 0 (min δ δ'), (∃ B h : Time → ℝ, AnchorEnvelope g L B h h₀) ∧
      ∃ σ q C c : ℝ, 0 < σ ∧ 1 < q ∧ 0 < C ∧ 0 < c ∧
        (∀ B h : Time → ℝ, AnchorEnvelope g L B h h₀ →
          ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ)) ∧
        ∀ b : ℝ, |b| ≤ h₀ → c * |b| ^ q ≤ g b - g 0 := by
    intro h₀ hh
    obtain ⟨B, h, _, _, _, _, -, -, -, hE, -⟩ := hsc h₀ ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
    obtain ⟨σ, C, hσ, hC, hdk⟩ := hdec h₀ ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
    have h₀1 : h₀ ≤ 1 := hh.2.trans ((min_le_left _ _).trans hδ1)
    obtain ⟨q, c, hq, hc, hp⟩ := power_of_decay hE h₀1 hσ hC (hdk B h hE) hev
    exact ⟨⟨B, h, hE⟩, σ, q, C, c, hσ, hq, hC, hc, hdk, hp⟩
  refine ⟨g, L, hgL, ⟨min δ δ', hpos, (min_le_left _ _).trans hδ1, hpow⟩, ?_⟩
  obtain ⟨-, _, _, _, c, -, -, -, hc, -, hp⟩ := hpow (min δ δ') ⟨hpos, le_rfl⟩
  exact gaps_of_power hsh ha hβ hD hpos hc hp

end TetrominoDeposition.Sh.Secants
