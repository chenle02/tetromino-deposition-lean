module

public import TetrominoDeposition.Cell.JointRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I J E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- Independent pairs, each with independent coordinates, give two
independent arrays. In the application both coordinates are counts. -/
lemma separate_rows {X Y : Ω → I → E} (mx : Measurable X) (my : Measurable Y)
    (h : iIndepFun (fun i ω => (X ω i,Y ω i)) P)
    (hi : ∀ i, IndepFun (fun ω => X ω i) (fun ω => Y ω i) P) :
    IndepFun X Y P := by
  let μ (i : I) := P.map (fun ω => X ω i)
  let ν (i : I) := P.map (fun ω => Y ω i)
  have hx : P.map X = Measure.infinitePi μ :=
    (h.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).map_fun_eq_infinitePi_map
      (fun _ => mx.eval)
  have hy : P.map Y = Measure.infinitePi ν :=
    (h.comp (fun _ => Prod.snd) (fun _ => measurable_snd)).map_fun_eq_infinitePi_map
      (fun _ => my.eval)
  have hxy : P.map (fun ω i => (X ω i,Y ω i)) =
      Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
    refine (h.map_fun_eq_infinitePi_map
      (fun _ => mx.eval.prodMk my.eval)).trans (congrArg Measure.infinitePi ?_)
    exact funext fun i => (hi i).map_prod_eq_prod_map_map mx.eval.aemeasurable my.eval.aemeasurable
  let e := (MeasurableEquiv.arrowProdEquivProdArrow E E I).symm
  apply (indepFun_iff_map_prod_eq_prod_map_map mx.aemeasurable my.aemeasurable).mpr
  rw [hx,hy]
  apply e.map_measurableEquiv_injective
  rw [Measure.map_map e.measurable (mx.prodMk my)]
  exact hxy.trans (Measure.infinitePi_prod_infinitePi (ν := ν) μ).symm

lemma indep_bool {X : Bool → Ω → E} (mx : ∀ i, Measurable (X i))
    (h : IndepFun (X true) (X false) P) :
    iIndepFun X P := by
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (mx i).aemeasurable).mpr
    (Measure.pi_eq ?_).symm
  intro s hs
  rw [Measure.map_apply (Measurable.of_eval mx)
    (MeasurableSet.univ_pi hs), Fintype.prod_bool,
    Measure.map_apply (mx true) (hs true), Measure.map_apply (mx false) (hs false)]
  have e : (fun ω i => X i ω) ⁻¹' univ.pi s =
      X true ⁻¹' s true ∩ X false ⁻¹' s false := by
    ext ω
    simp [and_comm]
  rw [e]
  exact h.measure_inter_preimage_eq_mul _ _ (hs true) (hs false)

end TetrominoDeposition.Cell
