/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Quantifier order
across all clock models.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofFixed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ)

open Graphical (Counts Clocks)
open Variables (Scales)

universe u

def Conclusions (S : Scales) (v : ℝ) : Prop :=
  Sh.Upright.Cylinder.Cover.{u} S ∧ Sh.Upright.Cylinder.Separation.{u} S ∧
    Sh.Upright.Cylinder.CloseLimit.{u} S v ∧ Sh.Upright.Cylinder.Inside.{u} S

/-- Constants chosen for one realization work for all models of this
law, including the product law used by the separation estimate. -/
lemma allModels {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) {S : Scales} {v : ℝ}
    (h : Cover (BarBand.law P N) S ∧ Separation (BarBand.law P N) S ∧
      CloseLimit (BarBand.law P N) S v ∧ Inside (BarBand.law P N) S) :
    Conclusions.{u} S v := by
  obtain ⟨hc,hs,hf,hi⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro K hK δ hδ
    obtain ⟨M,hM⟩ := hc K hK δ hδ
    refine ⟨M,fun h hh => ?_⟩
    obtain ⟨b,hb,he⟩ := hM h hh
    refine ⟨b,hb,?_⟩
    filter_upwards [he] with t ht r hr a y V _ Q _ U hu
    have ht' := ht r hr a y
    rw [same_law hn hu,mid_eq_target] at ht'
    exact ht'
  · intro K hK δ hδ
    obtain ⟨h,b,hh,hb,he⟩ := hs K hK δ hδ
    refine ⟨h,b,hh,hb,?_⟩
    filter_upwards [he] with t ht a y V _ Q _ U hu
    have ht' := ht a y
    rw [same_law hn hu,mid_eq_target] at ht'
    exact ht'
  · intro K hK δ hδ
    obtain ⟨h₀,hpos,he⟩ := hf K hK δ hδ
    refine ⟨h₀,hpos,fun h hh => ?_⟩
    filter_upwards [he h hh] with t ht a y V _ Q _ U hu
    have ht' := ht a y
    rw [same_law hn hu] at ht'
    exact ht'
  · intro D d β ξ w hd hD hβ hξ hw
    obtain ⟨σ,hσ,he⟩ := hi D d β ξ w hd hD hβ hξ hw
    refine ⟨σ,hσ,?_⟩
    filter_upwards [he] with t ht a y m ends V _ Q _ U hu
    have ht' := ht a y m ends
    unfold Priced at ht'
    rw [same_law hn hu,fail_eq_target] at ht'
    exact ht'

/-- The target allows any universe of models. If that universe has
no admissible clock, the tests under its universal quantifiers are empty. -/
lemma fromRealizations {S : Scales} {v : ℝ}
    (h : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let μ := BarBand.law P N
      Cover μ S ∧ Separation μ S ∧ CloseLimit μ S v ∧ Inside μ S) :
    Conclusions.{u} S v := by
  by_cases hex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  · obtain ⟨Ω,_,P,_,N,hn⟩ := hex
    exact allModels hn (h Ω P N hn)
  have vac (F : Measure AxisZ → Prop) : Sh.Upright.Bands.UnderClocks.{u} F := by
    intro Ω m P hp N hn
    exact (hex ⟨Ω,m,P,hp,N,hn⟩).elim
  refine ⟨?_,?_,?_,?_⟩
  · intro _ _ _ _
    exact ⟨0,fun _ _ => ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ _ => vac _⟩⟩
  · intro _ _ _ _
    exact ⟨1,1,one_pos,one_pos,Eventually.of_forall fun _ _ _ => vac _⟩
  · intro _ _ _ _
    exact ⟨1,one_pos,fun _ _ => Eventually.of_forall fun _ _ _ => vac _⟩
  · intro _ _ _ _ _ _ _ _ _ _
    exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ _ => vac _⟩

end TetrominoDeposition.Shells.Interior.BarIn
