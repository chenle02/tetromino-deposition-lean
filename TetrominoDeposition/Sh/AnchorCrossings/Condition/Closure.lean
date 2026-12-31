/- Le Chen. D1–D3, A3. Finite-box conditioning by addition on the square clocks. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Condition.Shared

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing

open Graphical Shells Shells.Insertion Shells.Lines
open Cell (AxisZ Tag)
open Shells.Diameter (Region)
open Shells.Common (plant blank blank_regular blank_quiet plant_spec point_added QuietEnds)

open BoxLaw

universe u

theorem condition : Parts.Condition.{u} := by
  intro _ _ _ _ Ω _ P _ N h Q
  let μ := Q.prod Q
  let f := Prod.map (record N) (record N)
  have hm := marked h
  have hrec : Measurable (record N) := Cell.stored_meas hm
  have hp : MeasurePreserving f (P.prod P) μ :=
    ⟨hrec.prodMap hrec,(Measure.map_prod_map _ _ hrec hrec).symm⟩
  have hμ : IsProbabilityMeasure μ := by
    rw [← hp.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  obtain ⟨read,hr,hins⟩ := translatedInsertion.{u}
  obtain ⟨hB,k,_,hK⟩ := hins 1 zero_lt_one Ω P N (fun _ => full) hm
  refine ⟨Seed,inferInstance,uniforms Unit,inferInstance,?_⟩
  intro R ht hs A ha hl hi hpos
  let s := R.lo
  let b : Band := ⟨R.hi-R.lo,hs.toFinset⟩
  have hb : 0 < b.span := sub_pos.mpr ht
  have eq : R = box s b := by
    simp only [s,b,box,show R.lo + (R.hi-R.lo) = R.hi by ring,Set.Finite.coe_toFinset]
  rw [eq] at hl hi ⊢
  have hq : ∀ᵐ w ∂P.prod P, RegularAxis (f w) ∧ QuietEnds s b.span (f w) := by
    filter_upwards [AxisShift.quiet_pair hm s,AxisShift.quiet_pair hm (s+b.span)]
      with w h₁ h₂
    exact ⟨h₁.1,fun z => ⟨h₁.2 z,h₂.2 z⟩⟩
  have he := event_mass hp hr hb ha hl hq (hB b hb (s,0))
  have had : Admissible μ read (request s b A) :=
    ⟨hb,event_meas ha,event_increasing hl hi,by rw [he]; exact hpos⟩
  have hf := hK Unit (asks s b A) (fun _ => had)
  have hc := BoxLaw.change hr hb hf.1
  refine ⟨_,_,hc,true_only,?_⟩
  intro D h₁ h₂ h₃ ι _ _ Θ _ hΘ
  exact BoxLaw.shared (on_core hc h₁ h₂ h₃) hΘ
    (one_clock hr hb hl ha (read_true h hr hb s) he hp hf)

end TetrominoDeposition.Sh.Crossing
