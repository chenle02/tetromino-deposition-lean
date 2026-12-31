/-
Le Chen. I12c. The two X04 conclusions for one normalized family. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Readout

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

lemma family (U : PriceUnits) (pc : Witness.PriceCap) (S : Scales) :
    FamilyWitness.{u} S := by
  intro Ω _ P _ N hN ζ α G hζ ha hg F
  constructor
  · filter_upwards with k l hl
    filter_upwards [hg.2.1] with ω hw
    filter_upwards [readout U hg hw (S := S) hl] with o ho
    obtain ⟨hq,he,hx,hy,hr,hs,_⟩ := ho
    intro hp
    rw [he] at hp
    rw [hx,hy,hr,hs]
    exact pc _ hq hp
  intro C₅ P₅ _ _ H
  obtain ⟨D₀,A,hD,hA,hB⟩ := H
  refine ⟨D₀,hD,fun D J hd hj => ?_⟩
  obtain ⟨C,M,hC,_,h⟩ := hB J hj
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop M] with k hk hk' l hl
  let d := experiment k ζ α l
  have had : d.Allowed S 4 (1/4) := allowed hk hζ ha hl
  have hb := h d hk' had Ω P N hN
  refine le_trans (b := P {ω | N ω ∉ A d}) ?_ ?_
  · refine measure_mono_ae ?_
    filter_upwards [hg.2.1] with ω hw
    intro bad hgood
    have hsim := (hA d).2 had (N ω) (hg.2.2.1 ω hw) hgood
    apply bad
    filter_upwards [readout U hg hw (S := S) hl] with o ho
    obtain ⟨hq,he,hx,hy,_,_,hc,hit⟩ := ho
    intro hp
    rw [he] at hp
    obtain ⟨_,hx',hy',_,hcap,hcount⟩ := (hsim.2 o hq).2 hp
    rw [hx,hy]
    refine ⟨hx',hy',hit D (hcount D hd),fun L hL => ?_⟩
    have ht := Real.log_nonneg (show (1:ℝ) ≤ 2+k by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hr := Real.rpow_nonneg ht P₅
    exact (hc L (by linarith)).trans (hcap L hL)
  · exact (ofReal_measureReal (μ := P) (s := {ω | N ω ∉ A d})).symm.le.trans
      (ENNReal.ofReal_le_ofReal hb)

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
