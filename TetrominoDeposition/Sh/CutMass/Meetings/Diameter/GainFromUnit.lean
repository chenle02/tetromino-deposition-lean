/- Le Chen. IV.1(1). Gain at arbitrary fixed radius and height. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Gain.Boxes
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Gain.Joint
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Ramp

open Graphical Shells Amplify

universe u

/-- Amplify the unit event by a fixed finite array of tests. Neither the number of tests nor the
lower probability depends on t,a,z. -/
theorem gainFromUnit : GainFromUnit.{u} := by
  intro unit g S hg hs Ω _ P _ N hn Q A H hA _
  obtain ⟨D,p,t₁,hD,hp,ht₁,hu⟩ := unit g S hg hs Ω P N hn
  obtain ⟨n,hdiv⟩ := choose_count hs A H
  let m := ((2*n:ℕ):ℝ)
  have hm : 0 < m := by
    unfold m
    exact_mod_cast (show 0 < 2*n by have := hdiv.pos; omega)
  obtain ⟨t₂,ht₂⟩ := eventually_atTop.1 (hs.grow.eventually (eventually_ge_atTop 2))
  refine ⟨outer D A n,p^(grid n).card,max S.t₀ (m*max t₁ t₂),
    by unfold outer; linarith only [hD,Nat.cast_nonneg (α:=ℝ) n],
    pow_pos hp _,le_max_left _ _,?_⟩
  intro t ht a z R
  let s := t/m
  have hlo : max t₁ t₂ ≤ s :=
    (le_div_iff₀ hm).mpr (by rw [mul_comm]; exact (le_max_right _ _).trans ht)
  have ht' := (le_max_left _ _).trans hlo
  have hr := ht₁.trans ht'
  have he : m*s = t := mul_div_cancel₀ _ hm.ne'
  have hb : 2 ≤ S.B s := ht₂ s ((le_max_right _ _).trans hlo)
  have hw : 4 ≤ S.W s := by
    change 4 ≤ (S.B s)^2
    nlinarith only [hb]
  obtain ⟨r,hr₀,hr',hfit⟩ := hdiv.width hs hA hr he hw
  obtain ⟨E,he',hl,hi⟩ := read S (g 0) a t z A H (outer D A n)
  refine ⟨E,he',hl,hi R,?_⟩
  unfold Q
  rw [mass hn he']
  refine (test_family hn hp (zero_lt_one.trans_le (hs.t₀_ge.trans hr))
    (hu s ht') (grid n) (fun u => a+u.1*s) (fun u => ⌊z⌋+u.2*r)).trans ?_
  exact measureReal_mono fun _ h => boxes hdiv hs hD hA hr he hw hr₀ hr' hfit h

theorem confinedGain (unit : Sh.Crossing.Confined.UnitGain.{u}) : ConfinedGain.{u} :=
  gainFromUnit unit

end TetrominoDeposition.Sh.Ramp
