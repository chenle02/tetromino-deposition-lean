/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. A common positive exponent for failure,
expected meeting weight and all late norms. Compare Sh.CutMass.Closure. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofWindow
public import TetrominoDeposition.Sh.UprightMassProofLoss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

lemma late (paths : UprightPaths.{u}) (U : PriceUnits) (meet : IntegratedMeeting.{u})
    (strict : Witness.Strict) (cap : Witness.PriceCap)
    {g : ℝ → ℝ} (phys : S.Physical g) (common : Trace.Common.{u} S)
    (rd : Readers) (tails : SizeTails.{u} S) (sharp : Sharp.{u} S)
    (hC : 2 ≤ C₀) (hc : 0 < c₀) (hP : 0 < P₅)
    (grad : GradientBound.{u} S C₀ c₀ C₅ P₅) : Late.{u} S C₀ c₀ := by
  intro ζ hζ
  obtain ⟨c,hc',A,r,hA,hr,h₁⟩ := late_event paths strict phys common hP grad hζ.1
  refine ⟨c/4,by positivity,⟨A,r,hA,hr,?_⟩,?_⟩
  · intro d hn hd Ω _ P _ N hN hz
    have he := (h₁ d hn hd Ω P N hN hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd.1 (show -c ≤ -(c/4) by linarith)) hA.le)
    have hh : 0 < (d.H:ℝ) := zero_lt_one.trans_le (hd.1.trans hd.2.1)
    obtain ⟨hE,-,hy⟩ := meet _ _ _ hN d.H hh d.list (fun k => (hd.2.2.2.2.2 k).1)
    refine ⟨he,?_⟩
    rw [Data.y,hy]
    refine ⟨?_,measureReal_le_one⟩
    have hm := probReal_compl_eq_one_sub₀ hE
    have hb := (measureReal_mono (μ := P) (s₂ := {ω | ¬ d.LateSuccess (N ω)})
      (s₁ := {ω | Bar.MeetBy (N ω) Bar.edgeMarks d.H d.H
      (uprightOffers d.list)}ᶜ) (fun _ hn h => hn h.1)).trans he
    rw [hm] at hb
    linarith
  intro p hp
  have hp' : 0 < p := by linarith
  obtain ⟨M,t,hM,-,h₂⟩ := total U cap rd tails sharp hC hc hP grad
    (2*p) (c/(4*p)) (by linarith) (by positivity)
  refine ⟨M*A^(2*p)⁻¹,max r t,by positivity,hr.trans (le_max_left _ _),?_⟩
  intro d hn hd Ω _ P _ N hN hz
  obtain ⟨nr,nt⟩ := max_le_iff.mp hn
  obtain ⟨E,hE,hb,hs⟩ := avoid (h₁ d nr hd Ω P N hN hz)
  have ht := (h₂ d nt hd Ω P N hN).2
  refine restricted_mass U cap hN hd (rare hp hd.1 hM.le hA.le ht hE.compl hb ?_) ?_
  · exact le_of_eq (by field_simp; ring)
  intro ω hω hm
  have hk : d.LateSuccess (N ω) := not_not.mp (hs ω hω)
  apply mass_zero hm hd (measurableSet_le measurable_const measurable_fst)
  exact fun o ho hq hpos => (hk.2 o ho hq).not_gt hpos

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
