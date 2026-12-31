/-
Le Chen. T:sh-order, I11c. A uniform first level from the two free times at scale r. Book,
Chapter 20. Adapts Shells.Common.ScaleTail with the A2 moment in place of slab costs.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Supply
public import TetrominoDeposition.Shells.Common.PanelStart
public import TetrominoDeposition.Shells.Interior.SepWidth
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Common (idx idx_mem start_idx)
open Diameter (grid)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)

private lemma index_mem {S : Scales} {r y : ℝ} {i : ℤ} (hw : 1 ≤ S.W r)
    (hi : i ∈ siteWindow y (S.W r)) : idx S r ⌊y⌋ i ∈ grid 8 := by
  have hi' : i ∈ siteWindow y (3*(2*(↑(1:ℕ):ℝ)*S.W r)) := by
    change |(i:ℝ)-y| ≤ _ at hi ⊢
    push_cast
    linarith only [hi,hw]
  have h := start_idx hw (le_refl 2) hi'
  norm_num at h
  exact h

/-- Even though the smaller band length has not yet been chosen, both
endpoints belong to a fixed finite list of bins at the larger scale. -/
lemma start_tail {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ r : ℝ in atTop, ∀ b : ℝ, 0 < b → b ≤ r/2 →
      ∀ u y : ℝ, ∀ E, Reads (Reaches D.pay (D.v 0) u b (D.S.W r) (T*D.S.B r) y) E →
        D.μ.real E ≤ ε := by
  obtain ⟨rate,c,C,ha,hc,hC,h⟩ := D.free
  let J := (grid 8).product (grid 8)
  let T := (J.card*C/ε+1)/rate
  let H := Real.exp (rate*T)
  have hH : 0 < H := Real.exp_pos _
  have ht : 0 < T := by unfold T; positivity
  have hsmall : (J.card:ℝ)*C ≤ H*ε := by
    rw [← div_le_iff₀ he]
    unfold H T
    rw [mul_div_cancel₀ _ ha.ne']
    exact le_trans (by linarith only : (J.card:ℝ)*C/ε ≤ J.card*C/ε+1+1) (Real.add_one_le_exp _)
  refine ⟨T,ht,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,
    Interior.sep_width D.physical (show (0:ℝ) < 1 by norm_num)] with r hr hr₀ hw b _ hb u y E he'
  rw [one_mul] at hw
  choose Z hz using fun i j => hr u ⌊y⌋ i j
  let F := fun a : ℤ × ℤ => {X | H ≤ Z a.1 a.2 X}
  have bound (a : ℤ × ℤ) : D.μ.real (F a) ≤ C/H := by
    have hn : 0 ≤ᵐ[D.μ] Z a.1 a.2 := Eventually.of_forall (hz _ _).2.2.1
    have hmark := mul_meas_ge_le_integral_of_nonneg hn (hz _ _).2.2.2.2.1 H
    rw [le_div_iff₀ hH,mul_comm]
    refine (hmark.trans (hz _ _).2.2.2.2.2).trans (mul_le_of_le_one_right hC.le ?_)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (abs_nonneg _))
  have hevent : D.μ.real E ≤ D.μ.real (⋃ a ∈ J, F a) := by
    rw [← D.transport he'.1]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have hp : ∀ᵐ ω ∂D.P, ∀ i j p, Free.Between D.S u r ⌊y⌋ i j (D.f ω) p →
        Real.exp (rate * (score D.pay (D.v 0) p / D.S.B r)) ≤ Z i j (D.f ω) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (hz i j).2.2.2.1
    have map (B : Set AxisZ) : D.P (D.f ⁻¹' B) ≤ D.μ B := by
      rw [← D.pres.map_eq]
      exact Measure.le_map_apply D.pres.measurable.aemeasurable _
    refine le_trans (measure_mono_ae ?_) (map _)
    filter_upwards [D.reg,hp] with ω hω hm hE
    obtain ⟨p,hp,hf,hl,hw',hs⟩ := (he'.2 _ hω.1).mp hE
    have h₁ := hw' p.first ⟨hp.1,le_rfl,hp.2.2.1⟩
    rw [← Diameter.splice_start (D.cut _ hω.1) hp] at h₁
    have h₂ : p.finish ∈ siteWindow y (D.S.W r) := hw' p.last ⟨hp.2.1,hp.2.2.1,le_rfl⟩
    let i := idx D.S r ⌊y⌋ p.start
    let j := idx D.S r ⌊y⌋ p.finish
    have hij : (i,j) ∈ J := Finset.mem_product.mpr ⟨index_mem hw h₁,index_mem hw h₂⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨(i,j),hij,?_⟩
    have hu := hl.trans (Selected.after_mono (show u+b ≤ u+r by linarith only [hb,hr₀]))
    refine le_trans ?_ (hm i j p ⟨hp,hf,hu,idx_mem hw _ _,idx_mem hw _ _⟩)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (D.physical.pos _ hr₀)).mpr hs) ha.le)
  refine hevent.trans ((measureReal_biUnion_finset_le J F).trans
    ((Finset.sum_le_sum fun a _ => bound a).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hH,mul_comm ε]
  exact hsmall

end TetrominoDeposition.Sh.A3
