/-
Le Chen. The profile side of the window cost: under a jointly stationary pair law every bond
has the same mean absolute gradient, and the gradient mass on 2k bonds has mean 2k times it,
also when k is drawn from the clocks. (M4d′).
-/
module

public import TetrominoDeposition.Speed.FlowGrowth
public import TetrominoDeposition.Speed.ProfileDynamics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell

abbrev Pair := Profile ℝ × Profile ℝ

lemma grad_measurable (i : ℤ) : Measurable (fun h : Profile ℝ => grad h i) :=
  (measurable_pi_apply (i+1)).sub (measurable_pi_apply i)

lemma gradPair_measurable : Measurable (gradPair : Pair → ℤ → ℝ × ℝ) :=
  Measurable.of_eval fun i =>
    ((grad_measurable i).comp measurable_fst).prodMk ((grad_measurable i).comp measurable_snd)

lemma gradMass_eq (h : Profile ℝ) (y : ℤ) (k : ℕ) :
    gradMass h y k = ∑ j ∈ Finset.range (2*k), |grad h (y - k + j)| := rfl

lemma gradMass_measurable (y : ℤ) (k : ℕ) : Measurable (fun h : Profile ℝ => gradMass h y k) :=
  Finset.measurable_sum _ fun _ _ => continuous_abs.measurable.comp (grad_measurable _)

variable {ρ : Measure Pair}

/-- One profile of the pair: the first for true, the second for false. -/
def side (c : Bool) (p : Pair) : Profile ℝ := if c then p.1 else p.2

lemma coord_measurable (c : Bool) : Measurable (side c) := by
  cases c
  · exact measurable_snd
  · exact measurable_fst

/-- Mean absolute gradient of one coordinate. -/
def bondMean (ρ : Measure Pair) (c : Bool) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal |grad (side c p) 0| ∂ρ

/-- Every bond has the same mean absolute gradient. -/
lemma bond_mean (hρ : JointlyStationary ρ) (c : Bool) (i : ℤ) :
    ∫⁻ p, ENNReal.ofReal |grad (side c p) i| ∂ρ = bondMean ρ c := by
  let φ : (ℤ → ℝ × ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal |if c then (v 0).1 else (v 0).2|
  have hφ : Measurable φ := by
    refine ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)
    cases c
    · exact measurable_snd.comp (measurable_pi_apply 0)
    · exact measurable_fst.comp (measurable_pi_apply 0)
  have hs : ∀ d : ℤ, Measurable (fun p : Pair => shift d (gradPair p)) := fun d =>
    Measurable.of_eval fun x => (measurable_pi_apply (x+d)).comp gradPair_measurable
  have key : ∀ d : ℤ, ∫⁻ p, φ (shift d (gradPair p)) ∂ρ = ∫⁻ v, φ v ∂(ρ.map gradPair) := by
    intro d
    rw [← lintegral_map hφ (hs d), (hρ.1 d).map_eq]
  have e : ∀ d : ℤ, ∀ p : Pair, φ (shift d (gradPair p)) =
      ENNReal.ofReal |grad (side c p) d| := by
    intro d p; cases c <;> simp [φ, shift, gradPair, side]
  have k1 := key i
  have k0 := key 0
  simp only [e] at k1 k0
  rw [bondMean, k1, k0]

/-- Mean gradient mass on 2k bonds. -/
lemma mass_mean (hρ : JointlyStationary ρ) (c : Bool) (y : ℤ) (k : ℕ) :
    ∫⁻ p, ENNReal.ofReal (gradMass (side c p) y k) ∂ρ =
      (2 * k : ℝ≥0∞) * bondMean ρ c := by
  simp_rw [gradMass_eq]
  have hm : ∀ j ∈ Finset.range (2*k), Measurable fun p : Pair =>
      ENNReal.ofReal |grad (side c p) (y - k + j)| := fun j _ =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((grad_measurable _).comp (coord_measurable c)))
  rw [lintegral_congr fun p => ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _,
    lintegral_finsetSum _ hm]
  simp_rw [bond_mean hρ c]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The gradient mass of one side, as a function of the pair and the count. -/
def massAt (c : Bool) (y : ℤ) (q : Pair × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (gradMass (side c q.1) y q.2)

lemma massAt_measurable (c : Bool) (y : ℤ) : Measurable (massAt c y) :=
  measurable_from_prod_countable_left fun k =>
    ENNReal.measurable_ofReal.comp ((gradMass_measurable y k).comp (coord_measurable c))

/-- With k drawn from the clocks, independently of the profiles. -/
lemma mass_mean_random {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    [SFinite ρ] (hρ : JointlyStationary ρ) (c : Bool) (y : ℤ)
    {K : Ω → ℝ≥0∞} (hK : Measurable K) {D : Ω → ℕ} (hD : Measurable D) :
    ∫⁻ z, K z.2 * massAt c y (z.1, D z.2) ∂(ρ.prod P) =
      ∫⁻ ω, K ω * ((2 * D ω : ℝ≥0∞) * bondMean ρ c) ∂P := by
  have h1 : Measurable fun z : Pair × Ω => (z.1, D z.2) :=
    measurable_fst.prodMk (hD.comp measurable_snd)
  have h2 : Measurable fun z : Pair × Ω => massAt c y (z.1, D z.2) :=
    (massAt_measurable c y).comp h1
  have h3 : Measurable fun z : Pair × Ω => K z.2 := hK.comp measurable_snd
  have hf : Measurable fun z : Pair × Ω => K z.2 * massAt c y (z.1, D z.2) := h3.mul h2
  refine (lintegral_prod_symm' _ hf).trans (lintegral_congr fun ω => ?_)
  have hm : Measurable fun p : Pair => massAt c y (p, D ω) :=
    (massAt_measurable c y).comp (measurable_id.prodMk measurable_const)
  dsimp only
  rw [lintegral_const_mul _ hm]
  unfold massAt
  rw [mass_mean hρ c y (D ω)]

end TetrominoDeposition.Speed
