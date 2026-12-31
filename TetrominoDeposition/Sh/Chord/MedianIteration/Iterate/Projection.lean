/-
Le Chen. P:sh-chord A4c. Transport the level and shift costs across the first projection.
Book, Chapters 14 and 20. Adapted from Cell/StripChoicesLevels and StripChoicesProjection.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Iterate.Grid
public import TetrominoDeposition.Sh.Chord.MedianIteration.Refresh
public import TetrominoDeposition.Sh.MarkReplace.Projection

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked.Iterate

open Graphical Cell
open Cell.Chord hiding Film frames flags tape childChanges

section Levels

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {F : Ω → ℝ} {G : Ω' → ℝ}
  {m z q π S C r A : ℝ} {b : Bool} {B : ℝ → ℝ}

lemma median (h : IdentDistrib F G P Q) (hm : isMedian Q G m) : isMedian P F m := by
  exact ⟨hm.1.trans_eq (congrArg ENNReal.toReal (h.measure_mem_eq
    (measurableSet_Iic (a:=m)))).symm,hm.2.trans_eq (congrArg ENNReal.toReal
      (h.measure_mem_eq (measurableSet_Ici (a:=m)))).symm⟩

lemma failure (h : IdentDistrib F G P Q)
    (hf : ∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(Q.real {f | x < |G f-m|})^(1/q)/B x) :
    ∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(P.real {f | x < |F f-m|})^(1/q)/B x := by
  obtain ⟨x,hx,hh⟩ := hf
  have hm : MeasurableSet {y : ℝ | x < |y-m|} := measurableSet_lt measurable_const (by fun_prop)
  have he : P.real {f | x < |F f-m|} = Q.real {f | x < |G f-m|} :=
    congrArg ENNReal.toReal (h.measure_mem_eq hm)
  exact ⟨x,hx,by rw [he];exact hh⟩

lemma level (h : IdentDistrib F G P Q) (hl : rampLevel P F B b m z q r A C S) :
    rampLevel Q G B b m z q r A C S := by
  have eq (d : Bool) (x : ℝ) : sideMass P F d m x = sideMass Q G d m x :=
    congrArg ENNReal.toReal (h.measure_mem_eq (measurableSet_lt measurable_const (side_measurable d m)))
  simp only [rampLevel,sideRatio,eq] at hl
  exact hl

lemma moment [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IdentDistrib F G P Q) (hm : rampMoment P F z q π C S) :
    rampMoment Q G z q π C S := by
  have he : P.real {f | F f = 0} = Q.real {f | G f = 0} :=
    congrArg ENNReal.toReal (h.measure_mem_eq (measurableSet_singleton 0))
  refine ⟨h.memLp_snd hm.1,hm.2.1.trans_eq he,hm.2.2.1.trans_eq h.variance_eq,?_⟩
  exact (h.comp (measurable_id.pow_const 2)).integral_eq.symm.trans_le hm.2.2.2

end Levels

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma product_usable (hc : Inputs μ ρ frames flags)
    {h : TailParameters} {m₀ a q : ℝ} (hk : h.K ∈ markUsable ρ frames flags m₀ h a q) :
    h.K ∈ markUsable (ρ.prod ρ) (frames ∘ Prod.fst) (flags ∘ Prod.fst) m₀ h a q := by
  have := law_instance ρ
  have hc' := Median.pullInputs hc (measurePreserving_fst (ν:=ρ))
  have hv : velocity (ρ.prod ρ) (frames ∘ Prod.fst) (flags ∘ Prod.fst) =
      velocity ρ frames flags := MarkReplace.velocity_model hc' hc
  refine ⟨hk.1,?_⟩
  intro t ht b hb z x hx
  have he := hk.2 t ht b hb z x hx
  unfold markError at he ⊢
  rw [hv]
  have hm : MeasurableSet {y : ℝ | x < |y - t * velocity ρ frames flags (m₀+b)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact (congrArg ENNReal.toReal
    ((MarkReplace.gain_equiv hc' hc t (m₀+b) z).measure_mem_eq hm)).trans_le he

lemma shift (hc : Inputs μ ρ frames flags) (T s : Time) (u : ℝ)
    (k : ℤ) (b : Bool) (m z q : ℝ) (j : ℕ) :
    let G := rampTail b m z q ∘ recordScore T u
    let X := G ∘ tape
    let L := fun i : ℕ => G ∘ slideRecord ((i:Time)*s) s k ∘ tape
    (∑ i ∈ Finset.range j, ∫ p : Film × Film, (X p.1 - L i p.1)^2 ∂ρ.prod ρ) =
    (∑ i ∈ Finset.range j, ∫ f, (X f - L i f)^2 ∂ρ) := by
  intro G X L
  apply Finset.sum_congr rfl
  intro i _
  have := law_instance ρ
  have h := MarkReplace.translate_projection hc (MeasurePreserving.id ρ)
    (D:=tape) (.of_forall fun _ => rfl) ((i:Time)*s) s T u k
  have hm := h.comp (ramp_meas b m z q)
  have ha : AEMeasurable (fun f => (X f - L i f)^2) ρ :=
    (hm.aemeasurable_snd.sub hm.aemeasurable_fst).pow_const 2
  exact (ramp_pull measurePreserving_fst ha).integral_eq

end TetrominoDeposition.Sh.Link.Marked.Iterate
