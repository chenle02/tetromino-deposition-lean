/- Le Chen. J1–J3. Construct one measurable input set and the preserving additions at every attempted radius. -/
module

public import TetrominoDeposition.Sh.Swap.Frequency
public import TetrominoDeposition.Sh.Swap.Expense

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs}

variable {τ : Measure Cut} {extra : ℕ → Set (Clock × Clock)} {K err : ℝ}

lemma enlarged (hh : t.MatchAt κ c extra p err) {err' : ℝ} (h : err ≤ err') :
    t.MatchAt κ c extra p err' := by
  obtain ⟨V,hV,hv,H⟩ := hh
  exact ⟨V,hV,hv.trans (ENNReal.ofReal_le_ofReal h),H⟩

lemma create_at [IsProbabilityMeasure κ] [IsProbabilityMeasure τ] {g : ℝ → ℝ}
    (hp : t.B.S.Physical g) (hM : t.M.Law)
    (hg : t.B.Geometry) (hU : t.B.ShellInput t.M) (hl : 1 ≤ t.L) (hu : t.L ≤ 3*t.n)
    (hc : ChangesAt t.B t.M t.n κ c C) (hb : 2 / (2:ℝ)^b ≤ t.B.h)
    (hd : ∀ i ∈ t.indices, t.covers i) (hq : 0 < p)
    (hlists : t.Allowed) (hmatch : t.MatchAt κ c extra p err) (herr : 0 ≤ err)
    (hn : 1 ≤ t.n) (hz : t.scale ≠ 0) (he : t.volume = t.scale • τ)
    (hs : t.scale ≤ ENNReal.ofReal (3*(t.n:ℝ)^(11/2:ℝ))) (hk : 0 < K)
    (hfail : MeasurableSet (t.losses κ c extra p b) ∧
      (Ordered.jointLaw τ t.M.μ).real (t.losses κ c extra p b) ≤ K * (t.n:ℝ)^(-19:ℝ))
    {err' : ℝ} (he' : err + 12996 * K * (t.n:ℝ)^(-4:ℝ) ≤ err') :
    t.Creates κ c p b err' := by
  have hm := hM.1
  obtain ⟨G,op,laws⟩ := hM.2.2.2.2 t.T
  have law := laws τ inferInstance
  have hpr : t.M.Preserves t.T G (Ordered.jointLaw τ t.M.μ) :=
    ⟨law.full,law.swap_law,law.fill_law,law.fresh⟩
  have hf := fixed hM hg hl hU.1 op hpr
  have hr := regular_ae hM hc (typical_ae hM hg op law hf hc)
  have hi := interior_ae hM hn hz he
  obtain ⟨Z,hZ,hz',h₁⟩ := Radii.conull_meas (hi.and hr)
  obtain ⟨V,hV,hv,h₂⟩ := hmatch
  let D := Z ∩ (t.losses κ c extra p b)ᶜ
  have hD : MeasurableSet D := hZ.inter hfail.1.compl
  refine ⟨fun j hj => attempt_meas hM hg hU (hf j) hc hj b p,V ∩ D,hV.inter hD,?_,?_⟩
  · have hle : Ordered.jointLaw τ t.M.μ Dᶜ ≤ Ordered.jointLaw τ t.M.μ (t.losses κ c extra p b) := by
      apply measure_mono_ae
      filter_upwards [hz'] with x hx hx'
      exact not_not.mp fun h => hx' ⟨hx,h⟩
    have hD' := (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans hfail.2
    have hcost := cost hM hlists (by exact_mod_cast hn) hl hu he hs hi hk hD'
    rw [compl_inter]
    refine (lintegral_union_le _ _ _).trans ((add_le_add hv hcost).trans ?_)
    rw [← ENNReal.ofReal_add herr (by positivity)]
    exact ENNReal.ofReal_le_ofReal he'
  intro x hx
  obtain ⟨hix,hrx⟩ := h₁ x hx.2.1
  obtain ⟨hw,bad,_,hbad,hx'⟩ := h₂ x hx.1
  constructor
  · refine count_attempts hx.2.2 hbad ?_
    intro j hj hbad' hsj hX ht
    obtain ⟨H,_,hH,h⟩ := hx' j hj hbad' hsj hX
    exact candidate hg hU op hc hq (hd j hj) hj hrx hsj ht hH h
  intro j hj ha
  exact preserve_set hp hM hg hU hl op (hf j) hc hb hd hj hix hrx (hw j hj ha.1.1) ha

end Trial

end TetrominoDeposition.Sh.Swap
