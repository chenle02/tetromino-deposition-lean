/-
Le Chen. A uniform range estimate from the last full passage. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Contract
public import TetrominoDeposition.Ring.ConditionalArray.ContractIterate
public import TetrominoDeposition.Ring.ConditionalArray.WordIndep
public import TetrominoDeposition.Ring.ConditionalArray.Spread
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Returns

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Short intervals are controlled by the cost alone. On longer intervals
the last block retains the incoming range only on its own failure event. -/
lemma range_bound.{u} {q M H : ℝ} (hq : 1 ≤ q) (hM : 0 < M) (hH : 0 < H) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}
      {α : unitInterval} {L : ℕ} [NeZero L], MarkedClocks α P N B → 3 ≤ L →
      ∀ v T A : ℝ, 0 < T → 0 < A →
      let e := ENNReal.ofReal q
      let w := fun s t ω => sliceWord L (N ω) (B ω) s t
      (∀ s t : Time, s ≤ t → (t:ℝ)-s ≤ T →
        MemLp (fun ω => cost (w s t ω) (v*((t:ℝ)-s))) e P ∧
        lpNorm (fun ω => cost (w s t ω) (v*((t:ℝ)-s))) e P ≤ M*A) →
      (∀ s t : Time, s ≤ t → (t:ℝ)-s = T →
        1 - 1/4 ≤ P.real {ω | allPairs (w s t ω) (v*((t:ℝ)-s)) (H*A)}) →
      ∀ s t : Time, s ≤ t → MemLp (fun ω => flatRange (w s t ω)) e P ∧
        lpNorm (fun ω => flatRange (w s t ω)) e P ≤ K*A := by
  obtain ⟨K,hK,iterate⟩ := contract_iterate.{u} hq hM hH
  refine ⟨K,hK,?_⟩
  intro Ω _ P _ N B α L _ hm hL v T A hT hA e w hcost hpairs
  let X (s t : Time) (ω : Ω) := flatRange (w s t ω)
  have mf : Measurable (flatRange (L:=L)) := measurable_of_countable _
  have mx (s t : Time) : Measurable (X s t) := mf.comp (slice_meas L hm s t)
  refine iterate T A hT hA P X ?_ ?_
  · intro s t hst ht
    obtain ⟨hz,hz'⟩ := hcost s t hst ht
    have hd : ∀ᵐ ω ∂P, ‖X s t ω‖ ≤ cost (w s t ω) (v*((t:ℝ)-s)) := by
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ X s t ω from flatRange_nonneg _)]
      exact flatRange_le (window_fits hL (N ω) (B ω) s t) _
    have ms := (mx s t).aestronglyMeasurable (μ:=P)
    exact ⟨hz.mono' ms hd,(ENNReal.toReal_mono hz.eLpNorm_ne_top
      (eLpNorm_mono_ae_real ms hd)).trans hz'⟩
  · intro s t u hst htu ht hx
    let h := v*((u:ℝ)-t)
    let F := {l : List (Letter L) | allPairs l h (H*A)}
    let G := w t u ⁻¹' F
    have mg : MeasurableSet G := slice_meas L hm t u (to_countable F).measurableSet
    have hp : P.real Gᶜ ≤ 1/4 := by
      have hg : 1 - 1/4 ≤ P.real G := hpairs t u htu ht
      rw [probReal_compl_eq_one_sub mg]
      linarith only [hg]
    have hi : IndepFun (X s t) (Gᶜ.indicator (fun _ => (1:ℝ))) P := by
      have mi : Measurable (Fᶜ.indicator (fun _ => (1:ℝ))) := measurable_of_countable _
      refine ((slice_indep L hm hst htu).comp mf mi).congr
        (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun ω => ?_)
      exact (Set.indicator_comp_right (w t u) (s:=Fᶜ) (g:=fun _ => (1:ℝ)) (x:=ω)).symm
    have hd : ∀ᵐ ω ∂P, X s u ω ≤
        (@ite ℝ (ω ∈ Gᶜ) (Classical.propDecidable _) (X s t ω) (2*(H*A))) + cost (w t u ω) h := by
      filter_upwards [regular_ae hm.1] with ω hn
      have hw : w s u ω = w s t ω ++ w t u ω := slice_append L hn (B ω) hst htu
      have hf : Fits (w t u ω) := window_fits hL (N ω) (B ω) t u
      unfold X
      rw [hw]
      exact flatRange_block hf (w s t ω) h (H*A)
    obtain ⟨hz,hz'⟩ := hcost t u htu ht.le
    obtain ⟨hy,hy'⟩ := contract hq hx (mx s u)
      (Eventually.of_forall fun _ => flatRange_nonneg _) hz mg.compl hp hi
      (mul_pos two_pos (mul_pos hH hA)).le hd
    rw [mul_assoc (2:ℝ) H A]
    exact ⟨hy,hy'.trans (add_le_add le_rfl hz')⟩

end TetrominoDeposition.Ring.Passages
