/-
Le Chen. T:sh-order, I10f. A uniform fixed enlargement excludes every cheap exit with
probability at least one half. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofExit
public import TetrominoDeposition.Sh.UprightForceProofRange
public import TetrominoDeposition.Shells.Interior.ExitOne
public import TetrominoDeposition.Shells.Variables.UnitRates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Anchor (axis)
open CuttingPlanarity (cutting)

universe u

lemma exclusion {S : Scales} {g : ℝ → ℝ} (paths : UprightPaths.{u}) (h : Dual.Standing S g)
    (hc : SlabCosts.{u} S g) {A : ℝ} (hA : 0 < A) (H : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ t : ℝ in atTop, ∀ (e : Time) (z : ℝ),
      let x := -((e:ℝ)+t)
      let I := siteWindow z (A*S.W t)
      let J := siteWindow ⌊z⌋ (D*S.W t)
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        1/2 ≤ P.real {ω | N ω ∉ escape (g 0) (H*S.B t) (before x) (before (x+t)) I J} := by
  have hS := h.physical
  obtain ⟨q,l,C,k,hcone,hC,_,hprob⟩ := hc (1/8) (by constructor <;> norm_num)
  obtain ⟨B₀,_,smaller⟩ := Ordinary.smaller h
  obtain ⟨F,hF,hq,hl⟩ := smaller q l hcone
  obtain ⟨u,hu,herr⟩ := Interior.exit_tail hC (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨D,_,hD,hrange⟩ := stay_in_range (ε := 1/8) hS hF (by norm_num) (by norm_num)
    hC hu k (A+1) H (by positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [hrange,eventually_ge_atTop S.t₀,hS.grow.eventually_ge_atTop 1]
    with t hr ht hb e z x I J Ω _ P _ N hn
  let y := ⌊z⌋
  obtain ⟨E,_,_,bad,hgood⟩ := hprob e t y u (hS.t₀_ge.trans ht) hu
  let G := escape (g 0) (H*S.B t) (before x) (before (x+t)) I J
  have hbad : P.real (N ⁻¹' G) ≤ 1/2 := by
    refine le_trans ?_ ((bad Ω P N hn).trans herr)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [(paths.search.2 Ω P N hn).1] with ω hω hmem he
    obtain ⟨p,hp,hi,hcost,ho⟩ := (escape_iff hω.1.1).mp hmem
    have hcmp := Ordinary.estimate paths.geometry h hcone hF hq hl (by norm_num : (1:ℝ)/8 ≤ 1)
      hω.1 (hgood _ hω.1 he)
    refine ho (hr x y _ (cutting _) hcmp p hp.1 (by rw [hp.2.1]; exact le_rfl)
      (by rw [hp.2.2]; exact le_rfl) ?_ hcost)
    have hw : 1 ≤ S.W t := one_le_pow₀ hb
    have hy : |z-y| ≤ 1 := by
      unfold y
      rw [abs_le]
      constructor <;> linarith [Int.floor_le z,Int.lt_floor_add_one z]
    change |(p.start:ℝ)-z| ≤ A*S.W t at hi
    linarith [abs_sub_le (p.start:ℝ) z y]
  change 1/2 ≤ P.real (N ⁻¹' G)ᶜ
  rw [probReal_compl_eq_one_sub ((escape_meas _ _ _ _ _ _).preimage hn.1)]
  linarith

end TetrominoDeposition.Sh.Upright.Forcing
