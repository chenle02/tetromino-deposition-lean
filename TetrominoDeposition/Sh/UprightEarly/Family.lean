/- Le Chen. I12b. Put both inequalities on the common normalized family at the exact horizon. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Embedding
public import TetrominoDeposition.Sh.UprightEarly.Tail

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

def sampleData (n : ℕ) (ζ a : ℝ) (l : Ordered.Offers) : Data :=
  ⟨n,((n:ℝ)^(1+ζ)).toNNReal,a,l⟩

lemma sampleAllowed (S : Scales) {ζ a : ℝ} (hz : ζ ∈ Ioo (0:ℝ) (1/2))
    (ha : a ∈ Icc 0 (eta S/4)) {n : ℕ} (hn : 1 ≤ (n:ℝ)) {l : Ordered.Offers}
    (hl : l.allowed n (S.W n) a) : (sampleData n ζ a l).Allowed S 4 (1/4) := by
  have ht : ((sampleData n ζ a l).H : ℝ) = (n:ℝ)^(1+ζ) :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨hn,?_,?_,ha,hl.1,fun i => ⟨(hl.2 i).1,?_,(hl.2 i).2.2⟩⟩
  · rw [ht]
    exact Real.self_le_rpow_of_one_le hn (by linarith [hz.1])
  · rw [ht]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hz.2])
  · change 1/4 * (n:ℝ)^(-a) * S.W n ≤ (l.j:ℝ) - l.site i
    rw [show 1/4 * (n:ℝ)^(-a) * S.W n = (n:ℝ)^(-a) * S.W n / 4 by ring]
    exact (hl.2 i).2.1

theorem familyEarly (A : UprightPaths.{u}) {S : Scales}
    (hs : SizeTails.{u} S) (he : Early.{u} S) : FamilyEarly.{u} S := by
  intro Ω _ P _ N hN ζ a G hz ha hG
  obtain ⟨C,c,n₀,hC,hc,hn₀,hs'⟩ := hs 4 (1/4) (by norm_num) (by norm_num)
  constructor
  · refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop n₀] with n hn
    intro l hl y hy
    let d := sampleData n ζ a l
    have hd : d.Allowed S 4 (1/4) := sampleAllowed S hz ha (hn₀.trans hn) hl
    obtain ⟨K,J,_,_,_,ht⟩ := hs' d hn hd
    have hh : (d.H:ℝ) = (n:ℝ)^(1+ζ) := Real.coe_toNNReal _ (by positivity)
    refine (measure_mono ?_).trans ((ofReal_measureReal (μ := P) (s :=
      {ω | C*d.H+y < max (K (N ω)+J (N ω)) (d.portSize (N ω))})).ge.trans
        (ENNReal.ofReal_le_ofReal (ht _ P N hN y hy)))
    intro ω hw
    change C*(n:ℝ)^(1+ζ)+y < (if ω ∈ G then Bar.reachVal (N ω) Bar.edgeMarks d.H
      ((n:ℝ)^(1+ζ)) (uprightOffers l) else 0) + (if ω ∈ G then
        Bar.stepsVal (N ω) Bar.edgeMarks d.H ((n:ℝ)^(1+ζ)) (uprightOffers l) else 0) at hw
    by_cases hω : ω ∈ G
    · rw [ite_eq_left hω,ite_eq_left hω,← hh] at hw
      exact lt_max_of_lt_right hw
    · rw [ite_eq_right hω,ite_eq_right hω,add_zero] at hw
      exact (not_lt.mpr (by positivity) hw).elim
  · intro D ε J hD hε hgap hJ
    obtain ⟨B,r,hB,hr,h⟩ := he 4 (1/4) D ε J (by norm_num) (by norm_num) hD hε hJ
    refine ⟨B,hB,?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn
    intro l hl
    let d := sampleData n ζ a l
    have hd : d.Allowed S 4 (1/4) := sampleAllowed S hz ha (hr.trans hn) hl
    have hb := (h d hn hd hgap Ω P N hN).2
    have hh : (d.H:ℝ) = (n:ℝ)^(1+ζ) := Real.coe_toNNReal _ (by positivity)
    have hb := ENNReal.ofReal_le_ofReal hb
    rw [ofReal_measureReal] at hb
    refine (measure_mono ?_).trans hb
    rintro ω ⟨ix,⟨hω,hq⟩,hi⟩
    exact ⟨ix,portPair A d D hD _ (hG.2.2.1 _ hω) _ _ (by rw [hh]; exact hq),hi⟩

end TetrominoDeposition.Sh.Upright.Cuts
