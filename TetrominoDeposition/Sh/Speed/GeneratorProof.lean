/-
T:sh-order K2b2. Right derivatives of local means and exponential means. Adapted from the
project's Cell/PatternContribution, GeneratorSum, SmallWindow, LocalDerivative and
GeneratorClosure. Book, Chapter 14. Physical time on the line.
-/
module

public import TetrominoDeposition.Sh.Speed.GeneratorProofUpdate

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Speed.GeneratorProof
open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A K : Finset ℤ} {p : ℤ × Mark} {t r : ℝ} {G : Profile ℝ → ℝ}

def future (N : Ω → Counts) (B : Ω → Marks) (t : ℝ) :=
  afterRecord N B t.toNNReal

lemma quiet_part (hg : LocalTest A G) (h : Inputs μ P N B)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (u : ℝ) :
    (∫ ω in future N B t ⁻¹' quietSet (region A) r.toNNReal,
      G (profile N B u (t+r) ω) ∂P) =
    voidProb (region A) r.toNNReal * mean P N B u G t := by
  have eq := factor hg h (quiet_meas (region A) r.toNNReal) u t
  simp only [prob_quiet h] at eq
  refine Eq.trans (setIntegral_congr_ae
    ((quiet_meas _ _).preimage (meas_after h t.toNNReal)) ?_) eq
  filter_upwards [search_event h.1] with ω hw he
  refine hg.agrees _ _ ?_
  unfold profile
  rw [Real.toNNReal_add ht hr]
  exact no_change (b:=B ω) (s:=t.toNNReal) hw.1 he u

lemma single_part (hg : LocalTest A G) (h : Inputs μ P N B)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (u : ℝ) (hp : p ∈ events (region A))
    (hy : LocalTest (expanded A p) (G ∘ launch u p)) :
    (∫ ω in future N B t ⁻¹' single (region A) r.toNNReal p,
      G (profile N B u (t+r) ω) ∂P) =
    voidProb (region A) r.toNNReal * r * μ.real {p.2} *
      mean P N B u (G ∘ launch u p) t := by
  have eq := factor hy h (meas_single (region A) r.toNNReal p) u t
  simp only [prob_single h hp,Real.coe_toNNReal r hr] at eq
  refine Eq.trans (setIntegral_congr_ae
    ((meas_single _ _ _).preimage (meas_after h t.toNNReal)) ?_) eq
  filter_upwards [search_event h.1] with ω hw he
  refine hg.agrees _ _ ?_
  unfold profile
  rw [Real.toNNReal_add ht hr]
  exact one_change (p:=p) (b:=B ω) (s:=t.toNNReal) hw.1 he u

/-- The derivative only sums over anchors that can write A. Enlarging
the region for the probability calculation does not change this sum. -/
lemma unchanged (hg : LocalTest A G) (hi : p.1 ∉ anchors A) (u : ℝ) :
    G ∘ launch u p = G := by
  funext f
  refine hg.agrees _ _ fun i h => ?_
  have off : i - p.1 ∉ footprint p.2 := fun hit => hi (writer h hit)
  exact ite_eq_right off

lemma generator_sum (hg : LocalTest A G) (μ : Measure Mark) [IsProbabilityMeasure μ]
    (u c : ℝ) (E : (Profile ℝ → ℝ) → ℝ) :
    (∑ p ∈ events (region A), c * μ.real {p.2} * E (G ∘ launch u p)) =
    c * (generator μ u A E G + (region A).card * E G) := by
  have sub : events (anchors A) ⊆ events (region A) := fun _ hp =>
    Finset.mem_product.mpr ⟨anchors_sub A (Finset.mem_product.mp hp).1, Finset.mem_univ _⟩
  have e : generator μ u A E G =
      ∑ p ∈ events (region A), μ.real {p.2} * (E (G ∘ launch u p) - E G) := by
    refine Finset.sum_subset sub fun p _ hp => ?_
    have hi : p.1 ∉ anchors A := fun h => hp (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    rw [unchanged hg hi, sub_self, mul_zero]
  rw [e]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_mul, rate_sum, sub_add_cancel]

def exceptional (N : Ω → Counts) (B : Ω → Marks) (A : Finset ℤ) (t r : ℝ) :=
  future N B t ⁻¹' remainder (region A) r.toNNReal

lemma exceptional_bound (h : Inputs μ P N B) (A : Finset ℤ) (t : ℝ) (hr : 0 ≤ r) :
    P.real (exceptional N B A t r) ≤ ((region A).card * r)^2 := by
  simpa only [exceptional,future,Real.coe_toNNReal r hr] using
    bound_remainder h (region A) r.toNNReal t.toNNReal

lemma increment (hg : LocalTest A G) (h : Inputs μ P N B)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (u : ℝ)
    (hy : ∀ p, LocalTest (expanded A p) (G ∘ launch u p)) :
    let E := mean P N B u
    let d := generator μ u A (fun F => E F t) G
    E G (t+r) = (∫ ω in exceptional N B A t r, G (profile N B u (t+r) ω) ∂P) +
      singleTerm (region A).card (E G t) d r := by
  let K := region A
  let E := fun F => mean P N B u F t
  let c := voidProb K r.toNNReal
  have hi : Integrable (fun ω => G (profile N B u (t+r) ω)) P :=
    integrable_test hg h u _
  have e := integral_cases (R:=future N B t) (meas_after h t.toNNReal) hi (region A) r.toNNReal
  have hs := Finset.sum_congr (s₁:=events (region A)) rfl
    (fun p hp => single_part hg h ht hr u hp (hy p))
  change mean P N B u G (t+r) = _
  refine e.trans ?_
  rw [quiet_part hg h ht hr u,hs]
  have hsum := generator_sum hg μ u (c*r) E
  unfold c K E at hsum
  rw [hsum]
  simp only [voidProb,Real.coe_toNNReal r hr,singleTerm,exceptional]
  ring

lemma exceptional_limit (hg : LocalTest A G) (h : Inputs μ P N B) (t u : ℝ) :
    Tendsto (fun r => (∫ ω in exceptional N B A t r, G (profile N B u (t+r) ω) ∂P) / r)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D,hi,hb⟩ := domination hg h u (t+1)
  refine rare_limit (S:=exceptional N B A t) (V:=fun r => G ∘ profile N B u (t+r))
    (region A).card (fun _ hr => exceptional_bound h A t hr.le) hi
    (fun _ => integrable_test hg h _ _) ?_
  filter_upwards [(gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono
    nhdsWithin_le_nhds] with r hr
  filter_upwards [hb] with ω hw
  exact (hw (t+r) (add_le_add_right (le_of_lt hr) t)).2

lemma formula_test (hg : LocalTest A G) (h : Inputs μ P N B)
    (u : ℝ) (hy : ∀ p, LocalTest (expanded A p) (G ∘ launch u p)) :
    Formula μ P N B u A G := by
  refine ⟨(continuous_mean hg h u).continuousOn,fun t ht => ⟨integrable_test hg h _ _,?_⟩⟩
  refine right_increment (k:=(region A).card) ?_ (exceptional_limit hg h t u)
  exact fun r hr => increment hg h ht hr.le u hy

end TetrominoDeposition.Sh.Speed.GeneratorProof

namespace TetrominoDeposition.Sh.Speed

/-- K2b2 for every mark law. Only stability under composition is needed
from the launch estimates. Both formulas use the same physical rates. -/
theorem generatorSupply.{w} : GeneratorSupply.{w} := by
  intro stable μ _ S _ P _ N B h u A F hf
  refine ⟨GeneratorProof.formula_test hf.test h u (fun p => (stable u A F hf p).test), ?_⟩
  intro θ
  exact GeneratorProof.formula_test (hf.test_exp θ) h u
    (fun p => (stable u A F hf p).test_exp θ)

end TetrominoDeposition.Sh.Speed
