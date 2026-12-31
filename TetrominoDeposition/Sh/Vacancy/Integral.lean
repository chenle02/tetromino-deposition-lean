/- Le Chen. X1a. Compact price support and integration of the finite sums. -/
module

public import TetrominoDeposition.Sh.Vacancy.Read
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

variable {D : Rows} {b : ℝ} {i j z : ℤ} {F H : Scores}

open MeasureTheory

lemma gain_nn (D : Rows) (z : ℤ) (b : ℝ) : 0 ≤ gain D z b := by
  unfold gain
  split
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  exact le_rfl

private lemma lower (h : BoundedRows D) (j : ℤ) {r K : ℝ}
    (hi : (↑r : WithBot ℝ) ≤ combined D b i)
    (hk : ∀ x, x = i-1 ∨ x = i → |(D.H x).unbotD 0| ≤ K) : r - K ≤ first D b j := by
  let y := dest (update D j) b i
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (h.cont y)
  have hv' := hk y (by unfold y dest; split <;> simp)
  rw [← hv,WithBot.unbotD_coe,abs_le] at hv'
  have he := (value_le (h.up j) b _).mp ((h.up j).base_eq b).le i
  have hh : ↑r + (↑v : WithBot ℝ) ≤ ↑(first D b j) := by
    refine le_trans (add_le_add ?_ hv.le) he
    rw [combined_update]; exact hi.trans (launch_ge _ _ _)
  rw [← WithBot.coe_add,WithBot.coe_le_coe] at hh
  linarith [hv'.1]

private lemma excess_bound (h : BoundedRows D) (hz : boundary D b z) (j : ℤ)
    {K : ℝ} (hk : 0 ≤ K) (hc : ∀ x, z-1 ≤ x → x ≤ z+1 → |(D.H x).unbotD 0| ≤ K)
    (m : Missing) (hm : z-1 ≤ m.site ∧ m.site ≤ z+1)
    (hu : m.score ≤ (D.A z).unbotD 0 + 1)
    (hw : m.score ≤ (D.B (z+1)).unbotD 0 + b + 1) :
    let p := (D.A z).unbotD 0 - (D.B (z+1)).unbotD 0
    let R := 1 + 2*K
    excess D b j m ≤ (Icc (p-R) (p+R)).indicator (fun _ => R) b := by
  intro p R
  have ea : ↑((D.A z).unbotD 0) = D.A z := by
    obtain ⟨u,he⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt (bot_le.trans_lt hz.1))
    rw [← he]; rfl
  have eb : ↑((D.B (z+1)).unbotD 0) = D.B (z+1) := by
    cases he : D.B (z+1)
    · have := hz.2; simp [he] at this
    rfl
  have l := lower (b := b) (i := z) h j (ea.le.trans (le_max_left _ _))
    (fun x hx => hc x (by omega) (by omega))
  have e : ↑((D.B (z+1)).unbotD 0 + b) ≤ combined D b (z+1) := by
    rw [WithBot.coe_add,eb]; exact le_max_right _ _
  have r := lower h j e (fun x hx => hc x (by omega) (by omega))
  have hm' := (abs_le.mp (hc m.site hm.1 hm.2)).2
  by_cases he : b ∈ Icc (p-R) (p+R)
  · rw [indicator_of_mem he,excess]
    apply max_le <;> unfold R <;> linarith
  rw [indicator_of_notMem he,excess]
  refine max_le ?_ le_rfl
  by_contra! hi
  apply he
  constructor <;> unfold p R <;> linarith

lemma gain_integrable (h : BoundedRows D) (z : ℤ) : Integrable (gain D z) := by
  let H := fun i => |(D.H i).unbotD 0|
  let K := max (H (z-1)) (max (H z) (H (z+1)))
  have hk : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  have hc : ∀ x, z-1 ≤ x → x ≤ z+1 → |(D.H x).unbotD 0| ≤ K := by
    intro x hx hy
    rcases (show x = z-1 ∨ x = z ∨ x = z+1 by omega) with rfl|rfl|rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let u := (D.A z).unbotD 0
  let v := (D.B (z+1)).unbotD 0
  let R := 1 + 2*K
  let I := Icc (u-v-R) (u-v+R)
  have hi : Integrable (I.indicator fun _ : ℝ => R) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  refine (hi.add hi).mono' (meas_gain h z).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro b
  rw [Real.norm_eq_abs,abs_of_nonneg (gain_nn _ _ _),gain,Pi.add_apply]
  split
  next hz =>
    apply add_le_add
    · exact excess_bound h hz z hk hc (missingLeft z u (v+b))
        (by simp only [missingLeft]; split <;> omega) (min_le_left _ _)
        ((min_le_right _ _).trans (by unfold v; linarith))
    · exact excess_bound h hz (z+1) hk hc (missingRight z u (v+b))
        (by simp only [missingRight]; split <;> omega)
        ((min_le_left _ _).trans (by unfold u; linarith)) (min_le_right _ _)
  have nn : 0 ≤ I.indicator (fun _ : ℝ => R) b :=
    indicator_nonneg (fun _ _ => by unfold R; linarith) _
  exact add_nonneg nn nn

lemma balance_rows (h : BoundedRows D) (ho : ∀ b, Sorted D b) : Balance D := by
  have off (b : ℝ) (hb : b ∉ exceptions D) := paired h (ho b) hb
  refine ⟨common_support h,fun b hb => ⟨off b hb,generator_eq h (ho b) (off b hb)⟩,
    fun z => ⟨gain_integrable h z,integral_nonneg (gain_nn D z)⟩,?_⟩
  obtain ⟨S,hS⟩ := common_support h
  have ae : generator D =ᵐ[volume] (fun b => ∑ z ∈ S, gain D z b) := by
    filter_upwards [(finite_ex h).countable.ae_notMem volume] with b hb
    exact (generator_eq h (ho b) (off b hb)).trans (tsum_eq_sum fun z hz => (hS b z hz).2.2)
  have hi : ∀ z ∈ S, Integrable (gain D z) := fun z _ => gain_integrable h z
  refine ⟨(integrable_finsetSum S hi).congr ae.symm,?_⟩
  rw [integral_congr_ae ae,integral_finsetSum S hi,tsum_eq_sum (s := S) (fun z hz => ?_)]
  · rfl
  · simp [price,funext (fun b => (hS b z hz).2.2)]

end TetrominoDeposition.Sh.Vacancy
