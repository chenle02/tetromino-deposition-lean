/- A closed-set form of the mapping theorem allowing errors on the original space. -/
module

public import TetrominoDeposition.Goe.StationaryBTarget
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace StationaryB

def tol (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma tol_pos (k : ℕ) : 0 < tol k := by unfold tol; positivity

lemma tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma tol_anti : Antitone tol := by
  intro i j hij
  unfold tol
  gcongr

variable {W Ω E F : Type} [MeasurableSpace W] [MeasurableSpace Ω]
  [MeasurableSpace E] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
  [MeasurableSpace F] [PseudoMetricSpace F] [BorelSpace F]
  {μ : Measure W} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace F] [BorelSpace F] in
/-- If every converging sequence of good observations forces convergence of the
outputs, a closed-set upper bound for the outputs costs at most the probability
of bad observations. Neither the good sets nor the outputs need be measurable. -/
theorem closed_upper {X : ℕ → W → E} {L : Ω → E}
    (h : TendstoInDistribution X atTop L (fun _ => μ) P)
    (Y : ℕ → W → F) (Z : Ω → F) (G : ℕ → ℕ → W → Prop)
    (mono : ∀ k l, k ≤ l → ∀ m w, G l m w → G k m w)
    {δ : ℝ} (bad : ∀ k, ∀ᶠ m in atTop, μ.real {w | ¬ G k m w} ≤ δ)
    (p : Ω → Prop)
    (seq : ∀ᵐ ω ∂P, p ω → ∀ (m : ℕ → ℕ) (w : ℕ → W), Tendsto m atTop atTop →
      (∀ k, G k (m k) (w k)) → Tendsto (fun k => X (m k) (w k)) atTop (𝓝 (L ω)) →
        Tendsto (fun k => Y (m k) (w k)) atTop (𝓝 (Z ω)))
    {C : Set F} (hc : IsClosed C) :
    ∃ A : Set Ω, NullMeasurableSet A P ∧ (∀ᵐ ω ∂P, ω ∈ A → p ω → Z ω ∈ C) ∧
      limsup (fun m => μ (Y m ⁻¹' C)) atTop ≤ P A + ENNReal.ofReal δ := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  let D : ℕ → Set E := fun k => closure {x | ∃ m ≥ k, ∃ w, G k m w ∧ Y m w ∈ C ∧ X m w = x}
  have hD (k : ℕ) : IsClosed (D k) := isClosed_closure
  have ha : Antitone D := by
    intro k l hkl
    apply closure_mono
    rintro x ⟨m, hm, w, hw, hy, hx⟩
    exact ⟨m, hkl.trans hm, w, mono k l hkl _ _ hw, hy, hx⟩
  have hle (k : ℕ) : limsup (fun m => μ (Y m ⁻¹' C)) atTop ≤
      P (L ⁻¹' D k) + ENNReal.ofReal δ := by
    have hp : limsup (fun m => μ (X m ⁻¹' D k)) atTop ≤ P (L ⁻¹' D k) := by
      have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (hD k)
      change limsup (fun m => (μ.map (X m)) (D k)) atTop ≤ (P.map L) (D k) at hp
      simpa only [Measure.map_apply_of_aemeasurable h.aemeasurable_limit (hD k).measurableSet,
        Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) (hD k).measurableSet] using hp
    have ev : ∀ᶠ m in atTop, μ (Y m ⁻¹' C) ≤ μ (X m ⁻¹' D k) + ENNReal.ofReal δ := by
      filter_upwards [eventually_ge_atTop k, bad k] with m hm hb
      have inc : Y m ⁻¹' C ⊆ (X m ⁻¹' D k) ∪ {w | ¬ G k m w} := by
        intro w hy
        by_cases hg : G k m w
        · exact Or.inl (subset_closure ⟨m, hm, w, hg, hy, rfl⟩)
        · exact Or.inr hg
      refine (measure_mono inc).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
      rw [← ofReal_measureReal (μ := μ) (s := {w | ¬ G k m w})]
      exact ENNReal.ofReal_le_ofReal hb
    refine (limsup_le_limsup ev).trans ?_
    rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
    exact add_le_add hp le_rfl
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := fun k => L ⁻¹' D k)
    (fun k => (h.aemeasurable_limit.nullMeasurableSet_preimage (hD k).measurableSet))
    (fun _ _ hkl => preimage_mono (ha hkl)) ⟨0, measure_ne_top _ _⟩
  refine ⟨⋂ k, L ⁻¹' D k, ?_, ?_,
    ge_of_tendsto (ht.add_const (ENNReal.ofReal δ)) (Eventually.of_forall hle)⟩
  · rw [← preimage_iInter]
    exact h.aemeasurable_limit.nullMeasurableSet_preimage
      (MeasurableSet.iInter fun k => (hD k).measurableSet)
  filter_upwards [seq] with ω hω
  intro hx hp
  have ex (k : ℕ) : ∃ m ≥ k, ∃ w, G k m w ∧ Y m w ∈ C ∧ dist (X m w) (L ω) < tol k := by
    have hk : L ω ∈ D k := mem_iInter.mp hx k
    obtain ⟨x, ⟨m, hm, w, hw, hy, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hk _ (tol_pos k)
    exact ⟨m, hm, w, hw, hy, by rwa [dist_comm]⟩
  choose m hm w hw hy hd using ex
  have hx' : Tendsto (fun k => X (m k) (w k)) atTop (𝓝 (L ω)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tol_zero.eventually_lt_const hε] with k hk using (hd k).trans hk
  exact hc.mem_of_tendsto (hω hp m w (tendsto_atTop_mono hm tendsto_id) hw hx')
    (Eventually.of_forall hy)

/-- Use upper bounds on closed sets with arbitrarily small losses. -/
theorem weak {Y : ℕ → W → F} {Z : Ω → F}
    (hm : ∀ m, AEMeasurable (Y m) μ) (hz : AEMeasurable Z P)
    (h : ∀ δ : ℝ, 0 < δ → ∀ C : Set F, IsClosed C →
      limsup (fun m => μ (Y m ⁻¹' C)) atTop ≤ P (Z ⁻¹' C) + ENNReal.ofReal δ) :
    TendstoInDistribution Y atTop Z (fun _ => μ) P := by
  refine ⟨hm, hz, tendsto_of_forall_isClosed_limsup_le' ?_⟩
  intro C hc
  change limsup (fun m => (μ.map (Y m)) C) atTop ≤ (P.map Z) C
  simp only [Measure.map_apply_of_aemeasurable (hm _) hc.measurableSet,
    Measure.map_apply_of_aemeasurable hz hc.measurableSet]
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  simpa using h δ (by exact_mod_cast hδ) C hc

end StationaryB
end TetrominoDeposition.Goe

namespace TetrominoDeposition.Goe.StationaryB

/-- The exceptional probabilities are uniform in the truncation radius. At each
limit point it suffices that all sufficiently large radii capture the maximizers. -/
theorem exhaust {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Set Ω} {r e : ℝ≥0∞} (p : ℕ → Ω → Prop)
    (hp : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, p j ω)
    (h : ∀ j, ∃ A : Set Ω, NullMeasurableSet A P ∧
      (∀ᵐ ω ∂P, ω ∈ A → p j ω → ω ∈ B) ∧ r ≤ P A + e) :
    r ≤ P B + e := by
  choose A ha hi hr using h
  let D := fun k => ⋃ j ≥ k, A j
  have hd (k : ℕ) : NullMeasurableSet (D k) P :=
    NullMeasurableSet.iUnion fun j => NullMeasurableSet.iUnion fun _ => ha j
  have hanti : Antitone D := fun _ _ hkl => iUnion₂_mono' fun j hj => ⟨j, hkl.trans hj, Subset.rfl⟩
  have ht := tendsto_measure_iInter_atTop hd hanti ⟨0, measure_ne_top _ _⟩
  have hle (k : ℕ) : r ≤ P (D k) + e :=
    (hr k).trans (add_le_add (measure_mono (fun _ ha => mem_iUnion₂.mpr ⟨k, le_rfl, ha⟩)) le_rfl)
  refine (ge_of_tendsto (ht.add_const e) (Eventually.of_forall hle)).trans
    (add_le_add (measure_mono_ae ?_) le_rfl)
  filter_upwards [hp, ae_all_iff.mpr hi] with ω ho hw
  intro hω
  obtain ⟨k, hk⟩ := eventually_atTop.mp ho
  obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp (mem_iInter.mp hω k)
  exact hw j h (hk j hj)

end TetrominoDeposition.Goe.StationaryB
