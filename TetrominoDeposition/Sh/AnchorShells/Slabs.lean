/-
Le Chen. Square IV.2. Specialize the local comparison of III.3 to one shell at its prescribed
position. Book, Chapter 20. The change of record is Shells.Costs.SlabCosts.line.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Payment
public import TetrominoDeposition.Shells.Costs.Forms

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Variables.Square

open Cell (AxisZ RecordZ)
open Graphical (Counts Clocks)
open Costs (place place_meas read_place right_eq one_le_span)
open Sh.AnchorShell (marked halfLaw)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ}

lemma line_costs (input : Sh.AnchorSlabCosts.{u}) (hg : Sh.Cuts.Speed.{u} g)
    (hs : S.Physical g) (hN : Clocks P N) :
    LineCosts (halfLaw P N) S g := by
  have hm := marked hN
  obtain ⟨B₀,hB,h⟩ := (input g S hg hs).2
  refine ⟨B₀,hB,fun ε h₀ h₁ => ?_⟩
  obtain ⟨F,C,k,hF,hC,hk,h⟩ := h ε ⟨h₀,h₁⟩
  refine ⟨F,hF,C,k,hC,hk,fun I u hu => ?_⟩
  obtain ⟨A,mA,lA,hp,hA⟩ := h (span I) (one_le_span I) (left I) 0 u hu Ω P N hN
  let f := Cell.stored N (fun _ => Sh.full)
  have ms : Measurable f := Cell.stored_meas hm
  have mE : MeasurableSet {x : RecordZ | place I (crop I x) ∉ A} :=
    (((place_meas I).comp (crop_meas I)) mA).compl
  refine ⟨{x | place I x ∈ A},place_meas I mA,?_,fun X hX hc hx => ?_⟩
  · change (P.map f).real {x | place I (crop I x) ∉ A} ≤ _
    rw [map_measureReal_apply ms mE]
    have he : P.real (f ⁻¹' {x | place I (crop I x) ∉ A}) =
        (P.prod P).real {w | place I (crop I (side I.1 (Prod.map f f w))) ∉ A} := by
      cases hi : I.1
      · exact (measurePreserving_snd (μ := P) (ν := P)).measureReal_preimage
          (ms mE).nullMeasurableSet |>.symm
      · exact (measurePreserving_fst (μ := P) (ν := P)).measureReal_preimage
          (ms mE).nullMeasurableSet |>.symm
    rw [he]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hp
    filter_upwards [AxisShift.quiet_pair hm (left I),AxisShift.quiet_pair hm (right I)]
      with w h₂ h₃ hw hn
    exact hw ((read_place lA h₂.1 fun z => ⟨h₂.2 z,h₃.2 z⟩).mpr hn)
  · have hc' : ∀ z, ¬ Launch X (left I) z ∧ ¬ Launch X (left I+span I) z := by
      rw [right_eq]; exact hc
    have hh := hA X hX hc' ((read_place lA hX hc).mp hx)
    intro a b ha hb h₂ h₃ h₄ x y
    have e := hh a b ha hb h₂ (h₃.trans_eq (right_eq I).symm) h₄ x y
    simp only [Interior.allowance,sub_zero] at e
    constructor
    · intro p hpath
      rw [History.anchorCost_eq hpath.1.1]
      exact e.1 p hpath
    · intro hz ht
      obtain ⟨p,hpath,hcost⟩ := e.2 hz ht
      exact ⟨p,hpath,by rw [History.anchorCost_eq hpath.1.1]; exact hcost⟩

end TetrominoDeposition.Shells.Variables.Square
