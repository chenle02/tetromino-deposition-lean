/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: BinsClosure. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Canonical
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Gain.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab site_finite)

universe u

open Graphical (Counts Clocks)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {S : Scales} {v : ℝ → ℝ} {C c t₀ : ℝ}

lemma bins (hn : Clocks P N) (hS : S.Physical v) (hC : 0 < C) (hc : 0 < c)
    (hI : AnchorInverseTails P N (v 0) S.B C c t₀) :
    Bins (P.prod P) (Prod.map (Amplify.film N) (Amplify.film N)) S (v 0) := by
  let h := Amplify.film N
  have hm := Cell.all_true (physicalInputs Ω P N hn (10,false) (Or.inl rfl))
  have hs : Measurable h := Cell.stored_meas hm
  have hf : Measurable (Prod.map h h) := hs.prodMap hs
  have hr : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map h h w) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae (Graphical.regular_ae hn),
      (Measure.quasiMeasurePreserving_snd (μ := P)).ae (Graphical.regular_ae hn)] with w h₁ h₂
    exact ⟨N w.1,N w.2,full,full,h₁,h₂,rfl⟩
  have h1 := hS.t₀_ge
  have M : PanelShift := panelShift
  refine bins_of_tail (t₁ := max S.t₀ t₀) (C := C) (s := c/2) M hf hr hC (by positivity)
    (le_max_left _ _) (by linarith [le_max_left S.t₀ t₀]) fun t ht a z n => ?_
  have ht0 : 0 < t := by linarith [le_max_left S.t₀ t₀]
  have hB := hS.pos t ht0
  obtain ⟨K, -, hK, hP⟩ := axisShift.{u}
  have mp := (hP 1 Ω P N (fun _ => full) hm (a+t) 0).1
  obtain ⟨A, hA⟩ := excess_reader (S.B t) (v 0) (S.W t) (-t) t z (n+1)
  have hmu : (P.prod P).map (Prod.map h h) = (P.map h).prod (P.map h) :=
    (Measure.map_prod_map P P hs hs).symm
  have e1 : {w | Excess (S.B t) (v 0) (S.W t) a t z (n+1) (Prod.map h h w)} =ᵐ[P.prod P]
      (fun w => K (a+t) 0 (Prod.map h h w)) ⁻¹' A := by
    filter_upwards [hr] with w hw
    have hk := hK (a+t) 0 _ hw
    refine Iff.trans ?_ (hA.2 _ hk.1).symm
    refine excess_iff M ht0.le fun r hr z => ?_
    obtain ⟨i, e⟩ := z
    have := hk.2 (-t+r) i e
    rw [add_zero, show -t + r + (a+t) = a + r by ring] at this
    rw [this]
    exact ⟨fun q => ⟨by linarith [hr.2], q⟩, fun q => q.2⟩
  have e2 : {w | Excess (S.B t) (v 0) (S.W t) (-t) t z (n+1) (Prod.map h h w)} =ᵐ[P.prod P]
      (Prod.map h h) ⁻¹' A := by
    filter_upwards [hr] with w hw
    exact (hA.2 _ hw).symm
  have e : (P.prod P).real {w | Excess (S.B t) (v 0) (S.W t) a t z (n+1) (Prod.map h h w)} =
      (P.prod P).real {w | Excess (S.B t) (v 0) (S.W t) (-t) t z (n+1) (Prod.map h h w)} := by
    rw [measureReal_congr e1, measureReal_congr e2, measureReal_def, measureReal_def,
      ← Measure.map_apply hf hA.1, hmu, ← mp.measure_preimage hA.1.nullMeasurableSet, ← hmu,
      Measure.map_apply hf (mp.measurable hA.1)]
    rfl
  rw [e, show 2*(c/2)*((n:ℝ)+1) = c*(n+1) by ring]
  exact canonical_tail hn hI (t := ⟨t, ht0.le⟩) ((le_max_right _ _).trans ht) hB z
    (by linarith [n.cast_nonneg (α := ℝ)])

/-- Identify the physical scale pointwise at positive times using Q10
uniqueness. There is no constraint at duration zero. -/
lemma inverse_bins (tails : AnchorInverseScale.{u}) (hn : Clocks P N)
    (hv : Cuts.Speed.{u} v) (hS : S.Physical v) :
    Bins (P.prod P) (Prod.map (Amplify.film N) (Amplify.film N)) S (v 0) := by
  obtain ⟨g,b,hi,C,c,t₀,hC,hc,ht,_,_,_,_,_,_,hh⟩ := tails
  obtain ⟨hg,htail,_⟩ := hh Ω P N hn
  have he : g = v := hg.symm.trans (funext (hv Ω P N hn))
  rw [he] at hi htail
  apply bins (t₀ := t₀) hn hS hC hc
  intro T hT s hs z hz
  have hb := (hi.1 T (ht.trans_le hT)).2.2 (S.B T) (hS.pos _ (ht.trans_le hT))
    (hS.inverse _ (ht.trans_le hT))
  dsimp only
  rw [hb]
  exact htail T hT s hs z hz

end TetrominoDeposition.Sh.Ramp.Cut
