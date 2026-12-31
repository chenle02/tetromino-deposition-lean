/-
Le Chen. P:sh-chord A2, Chapter 20, prescribed sites and many terminals. Adapted from
Cell/ConnectionParameters, ResidualSite and PrescribedSites.
-/
module

public import TetrominoDeposition.Sh.Many.Geometry
public import TetrominoDeposition.Sh.Many.Join

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Many

open Graphical Cell Cell.Chord

/-- Choose the speed above the outward slopes but strictly below the
clock. The radius for the second phase uses the original physical speed. -/
lemma parameters {rate ν c D v₀ : ℝ} (ha : 0 < rate) (hν : ν < rate) (hc : 0 < c) :
    ∃ b V g : ℝ, 0 < b ∧ b < rate ∧ 1 < V ∧
      v₀ + D ≤ ((rate-b)/2)*(V-1) ∧ 0 < g ∧ g ≤ c ∧ ν+g ≤ b := by
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha hν)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb
  let V := max 2 ((v₀+D)/((rate-b)/2)+1)
  have hV : 2 ≤ V := le_max_left _ _
  refine ⟨b,V,min c (b-ν),h₁,hb',by linarith,?_,lt_min hc (sub_pos.mpr h₂),
    min_le_left _ _,by linarith only [min_le_right c (b-ν)]⟩
  rw [mul_comm,← div_le_iff₀ (half_pos (sub_pos.mpr hb'))]
  exact le_sub_iff_add_le.mpr (le_max_right _ _)

/-- L:power-prescribed, with a single cutoff for all usable envelopes. -/
lemma prescribed.{u} (hG : Speed.Growth.{u}) (hR : MarkRun.{u}) : MarkPrescribed.{u} := by
  intro μ _ hμ Ω _ P _ N M hc m v a ν c q _ hc' hq hν hm
  let D := 96 * Real.exp 1
  have hfloor (u : ℝ) : chordClock μ*|u|-D ≤ velocity P N M u := by
    have h := ((hG μ hμ Ω P N M hc).2.2 u).1
    apply (div_le_div_iff_of_pos_right hμ).mp
    rw [sub_div,mul_div_cancel_left₀ _ hμ.ne']
    exact h
  obtain ⟨b,V,g,hb,hb',hV,hv,hg,hgc,hmargin⟩ :=
    parameters (D:=D) (v₀:=velocity P N M 0) hμ hν hc'
  filter_upwards [eventually_ge_atTop (1:ℝ),
    hR μ hμ Ω P N M hc D b V q (by unfold D; positivity) hfloor hb hb' hV hv hq,
    tp_shrink (by norm_num : (510:ℝ) < 609) 114 hg,
    tp_absorb (by norm_num : (-45:ℝ) < -3) 57,
    tp_absorb (by norm_num : (420:ℝ) < 712) 2,
    tp_grows (by norm_num : (0:ℝ) < 712) 2000,
    tp_absorb (by norm_num : (800:ℝ) < 801) 3] with T ht hf h₁ h₂ h₃ h₄ h₅
  intro H hH hr hp hk t s w e E hw hρ hs hu he he' hE hE' hE'' x y hx F
  unfold F
  rw [as_raw]
  have h := shift hc t s x y (bestValue v a s ((x:ℝ)-y)-54*e-m*((x:ℝ)-y))
  refine ⟨h.1,h.2.trans_le ?_⟩
  have hs' : tp T 890 ≤ (s:ℝ) := by
    rw [tp,show (890:ℝ)/1000 = 89/100 by norm_num]
    exact hs
  have he₀ : tp T 440 ≤ e := by
    rw [tp,show (440:ℝ)/1000 = 44/100 by norm_num]
    exact he
  have he₁ : T^((51:ℝ)/100) = tp T 510 := by unfold tp; norm_num
  rw [he₁] at he' hE'
  obtain ⟨j,hl,hl'⟩ := track_cut ht hs' hu h₅
  refine track hc hμ hH hr hp hq hk hw ((tp_pos ht _).trans_le he₀) hE hx
    j (by linarith only [h₄,hl]) (by positivity) ?_
  intro z hz
  obtain ⟨hdis,hcost⟩ := price (v:=velocity P N M) (m:=m) (speed_convex hc .output) hm
    ht hl ((tp_pos ht _).trans_le hs') hg hgc hmargin hV h₁ h₂ hw hρ he₀ he' hE hE' hE''
    (X:=(x:ℝ)-z) hz
  have hlow : tp T 420 ≤ (trackTime s j:ℝ) := by linarith only [hl,h₃]
  rw [tp,show (420:ℝ)/1000 = 42/100 by norm_num] at hlow
  rw [show tp T 430 = T^((43:ℝ)/100) by unfold tp; norm_num] at hcost
  exact (measureReal_mono (Run.miss_mono N M _ _ _ hcost)).trans
    (hf (trackTime s j) hlow hl' x z hdis).2

end TetrominoDeposition.Sh.Link.Many
