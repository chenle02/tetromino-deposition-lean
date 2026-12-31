/-
Le Chen. General jars. LaunchControl from the five adjacent bonds.
-/
module

public import TetrominoDeposition.Sh.Speed.LaunchVariation
public import TetrominoDeposition.Sh.Speed.JarBond
public import TetrominoDeposition.Cell.ReadControl

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ t : ℝ}

omit [IsProbabilityMeasure μ] in
lemma clock_atom (h : 0 < chordClock μ) :
    ∃ g, interacting g ∧ 0 < μ.real {g} := by
  classical
  by_contra! he
  refine h.ne' (Finset.sum_eq_zero fun g _ => ?_)
  by_cases hg : interacting g
  · rw [le_antisymm (he g hg) measureReal_nonneg, zero_mul]
  have hall : ∀ g : Mark, ¬interacting g → Landing.width g = 1 ∧ chordEdge g = 0 := by
    unfold interacting chordEdge
    decide +kernel
  simp [(hall g hg).1, (hall g hg).2]

omit [IsProbabilityMeasure μ] in
lemma read_integrable (h : Inputs μ P N M) (hf : LocalRead A F) (u t : ℝ) :
    Integrable (F ∘ profile N M u t) P := by
  have hm : AEMeasurable (profile N M u t) P :=
    (sampleProfile_meas u t).comp_aemeasurable (score_field_law h 0).aemeasurable_snd
  have hi : Integrable (fun ω => ∑ i ∈ A, profile N M u t ω i) P :=
    integrable_finsetSum _ (fun i _ => fromZero_int h .output u i t.toNNReal)
  refine ((integrable_const |F 0|).add hi).mono'
    (hf.measurable.comp_aemeasurable hm).aestronglyMeasurable ?_
  filter_upwards [search_event h.1] with ω hw
  have hp : 0 ≤ profile N M u t ω := fun _ => lineScore_nonneg hw.1 hw.2
  obtain ⟨i,hi',hb⟩ := hf.height _ hp
  rw [Real.norm_eq_abs]
  exact hb.trans (add_le_add le_rfl (Finset.single_le_sum (f := profile N M u t ω)
    (fun j _ => hp j) hi'))

lemma mean_variation (h : Inputs μ P N M) {g : Mark} (hg : interacting g)
    (ha : 0 < μ.real {g}) (u t : ℝ) (a : ℤ) :
    let X := fun ω => variation a (tilted u (profile N M u t ω))
    Integrable X P ∧ (∫ ω, X ω ∂P) ≤ 5 * (384 * Real.exp 1 ^ 2 / μ.real {g} + |u|) := by
  let Y (j : ℕ) (ω : Ω) :=
    |bond (sampleScores N M ω) (initialWindow t.toNNReal) u (a-1+j)|
  have he (ω : Ω) : variation a (tilted u (profile N M u t ω)) =
      ∑ j ∈ Finset.range 5, Y j ω := by
    refine Finset.sum_congr rfl fun j _ => congrArg abs ?_
    simp only [tilted,profile,bond,sampleScores,scores,scoreFromZero,Int.cast_add,Int.cast_one]
    ring
  intro X
  have hi (j) : Integrable (Y j) P := (bond_int h _ _ _).abs
  simp only [X,he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine (Finset.sum_le_sum (s := Finset.range 5) (fun (j : ℕ) _ => jar_bond_cost h hg ha t.toNNReal (a-1+j) u)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, le_refl]

universe w

theorem launchControl : LaunchControl.{w} := by
  refine ⟨fun u _ _ hf p => launch_read hf u p, ?_⟩
  intro μ _ hc U hU
  obtain ⟨g,hg,ha⟩ := clock_atom hc
  let K := 384 * Real.exp 1 ^ 2 / μ.real {g}
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨4 + 2 * (5 * (K + U)), by linarith, ?_⟩
  intro u hu A F hf p
  constructor
  · have h := gain_range hf u p 0
    rw [zero_variation] at h
    exact ⟨h.1,h.2.trans (by linarith)⟩
  intro Ω _ P _ N M h t _
  have hi := read_integrable h hf u t
  have hj := read_integrable h (launch_read hf u p) u t
  have hv := mean_variation h hg ha u t p.1
  change (∫ ω, ((F ∘ launch u p) ∘ profile N M u t) ω ∂P) -
    (∫ ω, (F ∘ profile N M u t) ω ∂P) ∈ Icc (0 : ℝ) _
  rw [← integral_sub hj hi]
  refine ⟨integral_nonneg (fun ω => (gain_range hf u p (profile N M u t ω)).1), ?_⟩
  have hb := integral_mono (hj.sub hi) ((integrable_const 4).add (hv.1.const_mul 2))
    (fun ω => (gain_range hf u p (profile N M u t ω)).2)
  simp only [Pi.add_apply, Pi.sub_apply] at hb
  rw [integral_add (integrable_const _) (hv.1.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hv.2.trans (by unfold K; gcongr)) (by norm_num)))

end TetrominoDeposition.Sh.Speed
