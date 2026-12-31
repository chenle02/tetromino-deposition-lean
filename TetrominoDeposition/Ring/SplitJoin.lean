/-
Le Chen. Joining ranked independent sequences while retaining the total clock. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.SplitTarget
public import TetrominoDeposition.Cell.JointRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → T}
  {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
  {ν : Measure E} {ρ : Measure F} {X : Ω → ℕ → E} {Y : Ω → ℕ → F}

/-- When the new sequence is independent of both previous observations
jointly, appending it at every rank preserves independence from K. -/
lemma split_join (mk : Measurable K) (hx : IID P ν X) (hy : IID P ρ Y)
    (ik : IndepFun K X P) (iy : IndepFun (fun ω => (K ω,X ω)) Y P) :
    let Z := fun ω k => (X ω k,Y ω k)
    IID P (ν.prod ρ) Z ∧ IndepFun K Z P := by
  have ixy : IndepFun X Y P := iy.comp measurable_snd measurable_id
  have lk := hasLaw_map (mk.aemeasurable (μ := P))
  have lx := hasLaw_map (hx.1.aemeasurable (μ := P))
  have ly := hasLaw_map (hy.1.aemeasurable (μ := P))
  have ind : IndepFun K (fun ω => (X ω,Y ω)) P := by
    refine (indepFun_iff_hasLaw_prodMk_prod lk (ixy.hasLaw_prod lx ly)).mpr ?_
    exact (measurePreserving_prodAssoc (P.map K) (P.map X) (P.map Y)).hasLaw.comp
      (iy.hasLaw_prod (ik.hasLaw_prod lk lx) ly)
  have mz : Measurable (fun p : (ℕ → E) × (ℕ → F) => fun k => (p.1 k,p.2 k)) :=
    Measurable.of_eval fun _ => measurable_fst.eval.prodMk measurable_snd.eval
  refine ⟨⟨mz.comp (hx.1.prodMk hy.1), Cell.join_rows hx.1 hy.1 hx.2.1 hy.2.1 ixy,
    fun k => ?_⟩, ind.comp measurable_id mz⟩
  have ie : IndepFun (fun ω => X ω k) (fun ω => Y ω k) P :=
    ixy.comp (measurable_pi_apply k) (measurable_pi_apply k)
  exact ie.hasLaw_prod (hx.2.2 k) (hy.2.2 k)

end TetrominoDeposition.Ring
