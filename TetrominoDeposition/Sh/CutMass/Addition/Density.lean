/-
Le Chen. A3, Chapter 20. One draw on two halves. Dominate the entire output, then forget
the unused half.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.Model

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)

open Shells.Insertion
open Common (actual source)
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {K : ℝ} {read : Reader} {q : Request} {k : Request → Rule}

def result (N : Ω → Counts) (read : Reader) (k : Request → Rule)
    (q : Request) (a : ℝ) (w : (Ω × Ω) × Seeds Unit) : AxisZ :=
  actual read k q a (pair N w.1,w.2)

lemma density (hn : Clocks P N) (hK : 1 ≤ K)
    (hm : K⁻¹ ≤ (mass (law P N) read q).toReal)
    (hf : FiniteChanges (P.prod P) (pair N) (law P N) read k (Common.single q))
    (a : ℝ) (U : Set AxisZ) (hU : MeasurableSet U) :
    ((P.prod P).prod (uniforms Unit)).real (result N read k q a ⁻¹' U) ≤
      K * (law P N).real U := by
  let μ := law P N
  have : IsProbabilityMeasure μ := (model hn).probμ
  obtain ⟨⟨he,_,hp,hout,_⟩,_⟩ := hf.2 (source a) Finset.univ
    (fun i _ j _ hj => (hj (Subsingleton.elim i j)).elim)
  let E := jointEvent read (Common.single q) (source a) Finset.univ
  have hf' : Measurable (actual read k q a) :=
    (hf.1.2.2.1 Finset.univ).2.comp (measurable_prodMk_left (x := source a))
  have hp' : μ E = mass μ read q := by
    simpa only [E,μ,Finset.univ_unique,Finset.prod_singleton,Common.single] using hp
  have hμ : K⁻¹ ≤ μ.real E := by rw [measureReal_def,hp']; exact hm
  have h₀ : 0 < K := zero_lt_one.trans_le hK
  have hinv : (μ.real E)⁻¹ ≤ K := by
    simpa only [one_div] using one_div_le_one_div_of_le (inv_pos.mpr h₀) hμ |>.trans_eq
      (show 1 / K⁻¹ = K by simp)
  have mp : MeasurePreserving (Prod.map (pair N) (id : Seeds Unit → Seeds Unit))
      ((P.prod P).prod (uniforms Unit)) (μ.prod (uniforms Unit)) :=
    (model hn).pres.prod (MeasurePreserving.id _)
  change (μ.prod (uniforms Unit)).map (actual read k q a) = ProbabilityTheory.cond μ E at hout
  refine (mp.measureReal_preimage (hf' hU).nullMeasurableSet).trans_le ?_
  change (μ.prod (uniforms Unit)).real (actual read k q a ⁻¹' U) ≤ K * μ.real U
  rw [measureReal_def,← Measure.map_apply hf' hU,hout,ProbabilityTheory.cond_apply he,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  exact mul_le_mul hinv (measureReal_mono inter_subset_right) measureReal_nonneg h₀.le

/-- No measurability assumption on the pathwise assertion is needed. -/
lemma project {F : Ω × Seeds Unit → Prop}
    (h : ∀ᵐ w ∂(P.prod P).prod (uniforms Unit), F (w.1.2,w.2)) :
    ∀ᵐ w ∂P.prod (uniforms Unit), F w := by
  have hp := MeasurePreserving.symm _ (measurePreserving_prodAssoc P P (uniforms Unit))
  obtain ⟨_,hw⟩ := (Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae h)).exists
  exact hw

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
