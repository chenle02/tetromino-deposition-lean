/-
Le Chen. T:sh-order, I13e–g. D1. Use the same unit-gain radius for every panel. Book,
Chapter 20. Uses the return reader and clock transport of Sh.UprightAddition.Gain.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ReturnMass
public import TetrominoDeposition.Sh.UprightAddition.Gain
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Graphical Addition Trace.Meet

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {v R : ℝ}

lemma radius (force : ForceBounds.{u} S v) : ∃ R, UnitGain.{u} S v R := by
  obtain ⟨R,p,t₁,hR,hp,ht,go⟩ := force 1 1 zero_lt_one zero_lt_one
  refine ⟨R,hR,p,t₁,hp,ht,?_⟩
  intro t ht' e a b pan z Ω _ P _ N h
  simpa only [one_mul] using (go t ht' e a b pan z Ω P N h).1

lemma unit_returns (hp : UprightPaths.{u}) (h : Clocks P N) (phys : S.Physical g)
    (unit : UnitGain.{u} S v R) : Returns (pairLaw P N) S v R := by
  obtain ⟨_,p,t₁,hp₀,ht,go⟩ := unit
  refine ⟨p,t₁,hp₀,ht,?_⟩
  intro s hs a i
  have hs₀ := zero_lt_one.trans_le (phys.t₀_ge.trans (ht.trans hs))
  have pan : panel 0 1 s (before (-s)) (before 0) := by
    refine ⟨⟨.inl rfl,.inl rfl,Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_zero.mpr hs₀)),?_⟩,?_,?_⟩
    · simpa [Anchor.post] using (Diameter.splice_before_lt_after 0).le
    · change -s = _
      simp
    · change (0:ℝ) = _
      simp
  obtain ⟨M,_,_,_,law,hM⟩ := read_clock hp h (a+s)
  obtain ⟨E,he,_⟩ := A3.return_read quarters S v a s i R
  have eq (X) (hx : RegularAxis X) :
      X ∈ E ↔ Return v a s (R*S.W s) (S.B s) i X := by
    rw [he.2 _ hx]
    simp only [A3.Return,Return,score_eq,centred,le_neg]
  refine ⟨E,⟨he.1,eq⟩,?_,?_,?_⟩
  · intro X Y hx hy heq
    apply propext
    change X ∈ E ↔ Y ∈ E
    rw [eq _ hx,eq _ hy]
    constructor
    · rintro ⟨p,hp,h₁,h₂,h₃,h₄⟩
      exact ⟨p,Interior.cyl_persist hp h₃ heq,h₁,h₂,h₃,h₄⟩
    · rintro ⟨p,hp,h₁,h₂,h₃,h₄⟩
      exact ⟨p,Interior.cyl_persist hp h₃ (fun t ht z hz => (heq t ht z hz).symm),
        h₁,h₂,h₃,h₄⟩
  · intro X Y hx hy t _ z _ hq hlo he
    exact (eq _ hy).mpr (return_increasing hlo hq hx hy ((eq _ hx).mp he))
  have hmass := (go s hs 0 _ _ pan i _ _ _ law).2
  rw [show (pairLaw P N).real E = _ from axis_transport h he.1]
  refine hmass.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hM,axis_support h] with w hw hx hg
  exact (he.2 _ hx.1).mpr (return_on_axis hw.2
    (by rw [one_mul,one_mul]; exact hg) (pow_pos (phys.pos s hs₀) 2))

end TetrominoDeposition.Sh.Upright.Crossing
