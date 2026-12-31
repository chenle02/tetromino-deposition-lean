module

public import TetrominoDeposition.Ordered.InterfacesTarget
public import TetrominoDeposition.Ordered.Guard
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X F A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {P : Measure Ω} {m b : ℕ} {ε η c M S D R C q : ℝ}

variable {d : Attempt (O × X) A} [IsProbabilityMeasure τ] [IsProbabilityMeasure Q]
  [IsProbabilityMeasure ρ]

lemma section_meas (h : Measurable d.output) (o : O) : Measurable (atCut d o) :=
  h.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

omit [IsProbabilityMeasure τ] in
lemma density_joint (h : Measurable d.output)
    (hd : ∀ᵐ o ∂τ, (Q.prod ρ).map (atCut d o) ≤ ENNReal.ofReal C • Q.map (Prod.mk o)) :
    ((τ.prod Q).prod ρ).map d.output ≤ ENNReal.ofReal C • (τ.prod Q) := by
  apply Measure.le_iff.mpr
  intro U hu
  let f : O × X × A → (O × X) × A := fun z => ((z.1,z.2.1),z.2.2)
  have hf : MeasurePreserving f (τ.prod (Q.prod ρ)) ((τ.prod Q).prod ρ) :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc τ Q ρ)
  rw [Measure.map_apply h hu, ← hf.measure_preimage (hu.preimage h).nullMeasurableSet,
    Measure.prod_apply ((hu.preimage h).preimage hf.measurable), smul_apply, smul_eq_mul,
    Measure.prod_apply hu,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hd] with o ho
  have hv := ho U
  rw [Measure.map_apply (section_meas h o) hu, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_prodMk_left hu] at hv
  exact hv

omit [IsProbabilityMeasure τ] in
lemma guarded_at (h : Measurable d.output) (hg : MeasurableSet d.guard) (hq : 0 < q)
    {o : O} (hd : (Q.prod ρ).map (atCut d o) ≤ ENNReal.ofReal C • Q.map (Prod.mk o))
    (hu : (1 + ENNReal.ofReal (C/q)) * Q (Prod.mk o ⁻¹' d.guardᶜ) ≤ ENNReal.ofReal (ε^200)) :
    Q.real (Prod.mk o ⁻¹' (d.guardTest ρ q)ᶜ) ≤ ε^200 := by
  let leak := chance ρ (atCut d o ⁻¹' d.guardᶜ)
  let E := Prod.mk o ⁻¹' d.guardᶜ
  have hm := hg.compl.preimage (section_meas h o)
  have hi : (∫⁻ x, leak x ∂Q) ≤ ENNReal.ofReal C * Q E := by
    have hp := hd d.guardᶜ
    rw [Measure.map_apply (section_meas h o) hg.compl, Measure.prod_apply hm,
      smul_apply, Measure.map_apply measurable_prodMk_left hg.compl] at hp
    exact hp
  have hb := meas_ge_le_lintegral_div (μ := Q) (measurable_chance (ρ := ρ) hm).aemeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  have hs : Prod.mk o ⁻¹' (d.guardTest ρ q)ᶜ ⊆ E ∪ {x | ENNReal.ofReal q ≤ leak x} := by
    intro x hx
    by_cases hx' : (o,x) ∈ d.guard
    · have hn : ¬ leak x ≤ ENNReal.ofReal q := fun hz => hx ⟨hx', hz⟩
      exact Or.inr (not_le.mp hn).le
    · exact Or.inl hx'
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ ε^200 by positivity), ofReal_measureReal]
  refine (measure_mono hs).trans ((measure_union_le _ _).trans (le_trans ?_ hu))
  rw [add_mul, one_mul]
  apply add_le_add le_rfl
  refine hb.trans ((ENNReal.div_le_div_right hi _).trans_eq ?_)
  rw [ENNReal.ofReal_div_of_pos hq, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

end TetrominoDeposition.Ordered
