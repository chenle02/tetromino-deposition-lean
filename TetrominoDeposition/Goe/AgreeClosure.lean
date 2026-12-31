/-
Le Chen. T:goe-flat: the agreement coupling of the candidate field, L:goe-coupling.
The limit at the rational pairs is extended to continuous kernels. Book, Chapter 18,
L:goe-coupling.
-/
module

public import TetrominoDeposition.Goe.FlatFromReferenceLinks
import TetrominoDeposition.Goe.AgreeLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal ENNReal

namespace TetrominoDeposition.Goe

/-- The values of a continuous kernel at the rational pairs. -/
def atRationals (f : C(ℝ × ℝ, ℝ)) (z : ℚ × ℚ) : ℝ := f (z.1, z.2)

lemma dense_pairs : DenseRange fun z : ℚ × ℚ => ((z.1 : ℝ), (z.2 : ℝ)) :=
  Rat.denseRange_cast.prodMap Rat.denseRange_cast

lemma atRationals_continuous : Continuous atRationals :=
  continuous_pi fun _ => continuous_eval_const _

lemma atRationals_injective : Injective atRationals := fun f g h =>
  DFunLike.coe_injective (dense_pairs.equalizer f.continuous g.continuous h)

/-- A measurable extension from the rational pairs, exact on continuous kernels. -/
lemma extension : ∃ E : (ℚ × ℚ → ℝ) → ℝ → ℝ → ℝ, Measurable E ∧
    (∀ f, Continuous (uncurry (E f))) ∧
    ∀ g : C(ℝ × ℝ, ℝ), ∀ x y, E (atRationals g) x y = g (x, y) := by
  let : MeasurableSpace C(ℝ × ℝ, ℝ) := borel _
  have : BorelSpace C(ℝ × ℝ, ℝ) := ⟨rfl⟩
  have : PolishSpace C(ℝ × ℝ, ℝ) := by
    have : TopologicalSpace.IsCompletelyMetrizableSpace C(ℝ × ℝ, ℝ) := by
      let := UniformSpace.metricSpace C(ℝ × ℝ, ℝ)
      infer_instance
    infer_instance
  obtain ⟨G, mG, hG⟩ := (atRationals_continuous.measurableEmbedding
    atRationals_injective).exists_measurable_extend measurable_id fun _ => ⟨0⟩
  refine ⟨fun f x y => G f (x, y), ?_, fun f => (G f).continuous, fun g x y => ?_⟩
  · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
      (continuous_eval_const (x, y)).measurable.comp mG
  · exact congrArg (fun k : C(ℝ × ℝ, ℝ) => k (x, y)) (congrFun hG g)

/-- Two continuous functions that agree at the rational pairs of an open set agree there. -/
lemma agree_open {O : Set (ℝ × ℝ)} (hO : IsOpen O) {f g : C(ℝ × ℝ, ℝ)}
    (h : ∀ z : ℚ × ℚ, ((z.1 : ℝ), (z.2 : ℝ)) ∈ O → atRationals f z = atRationals g z)
    {p : ℝ × ℝ} (hp : p ∈ O) : f p = g p := by
  by_contra hne
  have hV : IsOpen (O ∩ {p | f p ≠ g p}) := hO.inter (isOpen_ne_fun f.continuous g.continuous)
  obtain ⟨z, hz⟩ := dense_pairs.exists_mem_open hV ⟨p, hp, hne⟩
  exact hz.2 (h z hz.1)

/-- **L:goe-coupling**, the agreement coupling of the candidate field. -/
theorem candidateAgreement : FlatTransfer.CandidateAgreement := by
  intro α hα v hv T _ μ _ N A hm n _ hl Ω _ P _ K hK H
  obtain ⟨C, c, τ, hC, hc, hτ, hτ1, key⟩ := lattice_agreement hα hv hm hl
  refine ⟨C, c, τ, hC, hc, hτ, hτ1, fun h M R hh _ hM hR l a b hl3 hab disj => ?_⟩
  have r0 : 0 < h ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hh _
  obtain ⟨sel, hsel⟩ := (key h M R hh hM hR l a b hl3 (fun i => (hab i).2) disj).choice
  let O (i : Fin l) : Set (ℝ × ℝ) := {p | a i - h ^ (2 / 3 : ℝ) < p.2 ∧
    p.2 < b i + h ^ (2 / 3 : ℝ) ∧ |p.1 - p.2| < R ^ τ * h ^ (2 / 3 : ℝ) + h ^ (2 / 3 : ℝ)}
  have hO (i : Fin l) : IsOpen (O i) :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const))
  obtain ⟨U, pU, Y, mY, law, ind, agree⟩ := rational_coupling hα hm hl H hK.measurable hh sel
    (fun i => {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ O i}) _ (hsel.mono fun m g => by
      refine le_trans (measure_mono ?_) g
      intro w hw hn
      exact hw fun i z hz => hn i z.1 z.2 hz.1.le hz.2.1.le hz.2.2.le)
  obtain ⟨E, mE, cE, hE⟩ := extension
  -- the step of the field as a continuous function
  let k (ω : Ω) : C(ℝ × ℝ, ℝ) := ⟨fun p => K ω 0 p.1 h p.2,
    (hK.continuous ω).comp_continuous (f := fun p : ℝ × ℝ => (((0 : ℝ), p.1), h, p.2))
      (by fun_prop) fun _ => hh⟩
  have Ek (ω : Ω) : E (atRationals (k ω)) = stepsOf K h ω := by
    funext x y
    exact hE (k ω) x y
  have law' (o) : IdentDistrib (fun θ => E (Y o θ)) (stepsOf K h) U P := by
    have h1 := (law o).comp mE
    have h2 : (E ∘ fun ω (z : ℚ × ℚ) => K ω 0 z.1 h z.2) = stepsOf K h := funext Ek
    rw [h2] at h1
    exact h1
  -- almost surely every coordinate comes from a continuous function
  have cont (o) : ∀ᵐ θ ∂U, ∃ g : C(ℝ × ℝ, ℝ), Y o θ = atRationals g := by
    let D : Set (ℚ × ℚ → ℝ) := {f | ∀ z : ℚ × ℚ, E f z.1 z.2 = f z}
    have mD : MeasurableSet D := by
      simp only [D, ofPred_forall]
      refine MeasurableSet.iInter fun z => measurableSet_eq_fun ?_ (measurable_pi_apply z)
      have h1 : Measurable fun g : ℝ → ℝ → ℝ => g z.1 z.2 :=
        (measurable_pi_apply (z.2 : ℝ)).comp (measurable_pi_apply (z.1 : ℝ))
      exact h1.comp mE
    have h1 : ∀ᵐ θ ∂U, Y o θ ∈ D :=
      (law o).symm.ae_mem_snd mD (Eventually.of_forall fun ω z => hE (k ω) z.1 z.2)
    exact h1.mono fun θ hθ => ⟨⟨fun p => E (Y o θ) p.1 p.2, cE _⟩, funext fun z => (hθ z).symm⟩
  refine ⟨ℕ → ℝ, inferInstance, U, pU, fun θ => E (Y none θ), fun i θ => E (Y (some i) θ),
    fun θ => cE _, fun i θ => cE _, law' none, fun i => law' (some i),
    ind.comp (fun _ => E) fun _ => mE, le_trans (measure_mono_ae ?_) agree⟩
  filter_upwards [ae_all_iff.2 cont] with θ hθ hn hg
  refine hn fun i y hy x hxy => ?_
  obtain ⟨f, hf⟩ := hθ none
  obtain ⟨g, hg'⟩ := hθ (some i)
  rw [hf, hg', hE, hE]
  refine agree_open (hO i) (fun z hz => ?_) (p := (x, y))
    ⟨by linarith [hy.1], by linarith [hy.2], by linarith⟩
  rw [← hf, ← hg']
  exact hg i z hz

end TetrominoDeposition.Goe
