/-
Le Chen. T:sh-order, I11c. Transfer a confined return between two pre-launch cuts. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Quarters
public import TetrominoDeposition.Sh.UprightAddition.Slide
public import TetrominoDeposition.Sh.UprightAddition.Sample
public import TetrominoDeposition.Sh.UprightAddition.ReturnRead
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Graphical PanelShift Trace.Meet

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {v a s R : ℝ} {i : ℤ}

lemma return_on_axis {X : AxisZ} {n : Counts}
    (hm : ∀ t ≤ a+s, ∀ z, Launch X t z ↔ Launch (Anchor.axis n) (t + -(a+s)) z)
    (hg : boxGain v (1*S.B s) (before (-s)) (before 0)
      (siteWindow i (1*S.W s)) (siteWindow i (R*S.W s)) n) (hw : 0 < S.W s) :
    A3.Return quarters S v a s i R X := by
  have hi : i ∈ siteWindow (i:ℝ) (1*S.W s) := by
    change |(i:ℝ)-i| ≤ _
    simpa using hw.le
  obtain ⟨p,hp,hi,hj,hc,hs⟩ := hg i hi i hi
  have hx : ∀ t, -s ≤ t → t ≤ 0 → ∀ z,
      Launch (Anchor.axis n) t z ↔ Launch X (t+(a+s)) z := by
    intro t _ ht z
    have e := hm (t+(a+s)) (by linarith) z
    rw [add_neg_cancel_right] at e
    exact e.symm
  have hv := translate_segment hx hp.1 hp.2.1.ge
    (hp.2.2.trans_le (Diameter.splice_before_lt_after _).le)
  refine ⟨carry (a+s) p,⟨hv,?_,?_⟩,hi,(finish_carry _ p).trans hj,confined_carry _ hc,?_⟩
  · change slide (a+s) p.first = _
    rw [hp.2.1,slide_before,show -s+(a+s) = a by ring]
  · change slide (a+s) p.last = _
    rw [hp.2.2,slide_before,zero_add]
  · rw [score_eq,centred_carry,centred]
    linarith only [hs]

/-- The two-endpoint gain bound includes the pair (i,i). Its
subevent of confined returns has a measurable local reader. -/
lemma gain (hp : UprightPaths.{u}) (h : Clocks P N) (phys : S.Physical g)
    (force : ForceBounds.{u} S v) : A3.Gain (pairLaw P N) quarters S v := by
  obtain ⟨R,p,t₁,_,hp₀,ht,go⟩ := force 1 1 zero_lt_one zero_lt_one
  refine ⟨R,p,t₁,hp₀,ht,?_⟩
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
  obtain ⟨E,he,hlocal⟩ := A3.return_read quarters S v a s i R
  refine ⟨E,he,hlocal,?_⟩
  have hmass := (go s hs 0 _ _ pan i _ _ _ law).1.2
  rw [show (pairLaw P N).real E = _ from axis_transport h he.1]
  refine hmass.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hM,axis_support h] with w hw hx hg
  exact (he.2 _ hx.1).mpr (return_on_axis hw.2 hg (pow_pos (phys.pos s hs₀) 2))

end TetrominoDeposition.Sh.Upright.Addition
