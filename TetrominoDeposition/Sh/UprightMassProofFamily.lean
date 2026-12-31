/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Late success on the experiment supplies
CommonSite and hence all four time bounds. The experiment and readout are from Sh.Gradients.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassTarget
public import TetrominoDeposition.Sh.Gradients.Readout
public import TetrominoDeposition.Exchange.TimesClosure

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

open Gradient (experiment allowed horizon readout)

lemma commonSite (U : PriceUnits) (h : Late.{u} S 4 (1/4)) (hN : Clocks P N)
    {a : ℝ} {G : Set Ω} (hz : ζ ∈ Ioo (0:ℝ) (1/2)) (ha : a ∈ Icc 0 (eta S/4))
    (hx : a ≤ eta S * ζ / 8) (hg : Exchange.GoodSet P N (fun _ _ => true) ζ G) :
    (uprightFamily N S.B ζ a G).CommonSite P := by
  obtain ⟨δ,hδ,⟨C,n₀,hC,_,ht⟩,_⟩ := h ζ hz
  refine ⟨δ,C,hδ,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop n₀] with k hk hk' l hl
  let d := experiment k ζ a l
  have hd : d.Allowed S 4 (1/4) := allowed hk hz ha hl
  have hb := (ht d hk' hd Ω P N hN ⟨horizon k ζ a l,hx⟩).1
  refine le_trans (b := P {ω | ¬ d.LateSuccess (N ω)}) ?_
    ((ofReal_measureReal (μ := P) (s := {ω | ¬ d.LateSuccess (N ω)})).symm.le.trans
      (ENNReal.ofReal_le_ofReal hb))
  apply measure_mono_ae
  filter_upwards [hg.2.1] with ω hw
  intro hbad hs
  rcases hbad with hmeet|hmass
  · apply hmeet
    refine ⟨hw,?_⟩
    have hm := hs.1
    rw [show (d.H : ℝ) = (k:ℝ)^(1+ζ) from horizon _ _ _ _] at hm
    exact hm
  · apply hmass
    filter_upwards [readout U hg hw (S := S) hl] with o ho
    intro hage
    refine ho.2.1.trans (hs.2 o ?_ ho.1)
    rw [show (d.H : ℝ) = (k:ℝ)^(1+ζ) from horizon _ _ _ _]
    exact hage

lemma family (U : PriceUnits) (laws : FamilyLaws.{u}) (S : Scales)
    (hη : 0 < eta S) (ear : FamilyEarly.{u} S) (cnt : FamilyCount.{u} S)
    (wit : FamilyWitness.{u} S) (h : Late.{u} S 4 (1/4)) :
    FamilyMass.{u} S := by
  intro Ω _ P _ N hN ζ a G hz ha hx hg F
  have hs := commonSite U h hN hz ha hx hg
  refine ⟨hs,?_⟩
  intro C₅ P₅ b₀ hc hp hb hgrad
  obtain ⟨hR,_,hM⟩ := laws Ω P N S.B ζ a G hN hg
  obtain ⟨hT,hY⟩ := ear Ω P N hN ζ a G hz ha hg
  obtain ⟨hC,hW⟩ := wit Ω P N hN ζ a G hz ha hg
  have hZ := cnt Ω P N hN ζ a G hz ha hg
  exact (Exchange.times P₅ b₀ hp hb Ω P F (eta S) zero_lt_one le_rfl hz.1 hz.2 hη ha.1 ha.2
    hR hM hT hZ hY hC (hW C₅ P₅ hc hp hgrad) hs).1

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
