/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. One gradient event and the two fixed ordinary
diameter events. The union bound follows Sh.PositiveCuts.Event. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofProjection

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {S : Scales} {C b c : ℝ}

lemma event (hc : 0 < c) (hd : FreeDiameter.{u} S c)
    (hw : GradientBound.{u} S 4 (1/4) C b) :
    OnRange.{u} S 4 (1/4) fun A Ω _ P N d =>
      (∀ J : Bool, ∀ i, |((group d J).site i : ℝ)| ≤ (d.H : ℝ)^2) →
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ A * d.n^(-c) ∧
        ∀ ω ∈ E, Supported d (N ω) C b ∧
          Close d (N ω) (S.B ((d.H : ℝ)^(3/4 : ℝ))) ((d.H : ℝ)^(-c) * S.W d.H) := by
  obtain ⟨K,hK,ht⟩ := hd
  obtain ⟨T,hd⟩ := eventually_atTop.1 ht
  obtain ⟨B,n,hB,hn',hw⟩ := gradient hw hc
  refine ⟨B+(K+K),max n T,by positivity,hn'.trans (le_max_left _ _),?_⟩
  intro d hn ha Ω _ P _ N hN hs
  obtain ⟨F,hf,hf',hw⟩ := hw d ((le_max_left _ _).trans hn) ha Ω P N hN
  have hd' (J : Bool) := hd d.H (((le_max_right _ _).trans hn).trans ha.2.1)
    (-(d.H:ℝ)) _ (group d J).site (by rw [Real.rpow_two]; exact hs J)
  obtain ⟨G,hg,hg',hg''⟩ := projected (A := group d true) hN (hd' true)
  obtain ⟨H,hh,hh',hh''⟩ := projected (A := group d false) hN (hd' false)
  refine ⟨F ∩ (G ∩ H),hf.inter (hg.inter hh),?_,?_⟩
  · have hle : K * (d.H : ℝ)^(-c) ≤ K * d.n^(-c) := by
      have hn' := zero_lt_one.trans_le ha.1
      rw [Real.rpow_neg (hn'.le.trans ha.2.1),Real.rpow_neg hn'.le]
      have ht' := hn'.trans_le ha.2.1
      gcongr
      exact ha.2.1
    rw [compl_inter,compl_inter,add_mul,add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hf' ((measureReal_union_le _ _).trans
      (add_le_add (hg'.trans hle) (hh'.trans hle))))
  · rintro ω ⟨ho,hg₁,hh₁⟩
    refine ⟨hw ω ho,?_⟩
    intro J
    cases J
    · exact hh'' ω hh₁
    · exact hg'' ω hg₁

end TetrominoDeposition.Sh.Upright.Refill.First
