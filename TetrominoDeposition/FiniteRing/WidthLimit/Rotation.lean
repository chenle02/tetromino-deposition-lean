/-
Le Chen. T:width-limit. Averaging a finite sample over all ring rotations. Book, Chapter 6.
-/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Average

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

/-- Every site of the sample sweeps the whole ring, even with repeated sites. -/
private lemma rotation_identity {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [Nonempty ι]
    (z : ι → ZMod L) (q : ℕ) (h : Surface L) :
    sample (fun d : ZMod L => sample (fun i => h (z i + d) ^ q)) = avg q h := by
  have he (i : ι) : (∑ d : ZMod L, h (z i + d) ^ q) = ∑ x, h x ^ q :=
    Equiv.sum_comp (Equiv.addLeft (z i)) (fun x => h x ^ q)
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold sample avg mean
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn, ZMod.card]

/-- Jensen over the rotations compares the full average with any fixed sample. -/
lemma rotate_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ} [NeZero L] {H : Ω → Surface L} (hs : Statistics P H) (q : ℕ)
    (hm : ∀ x, MemLp (fun ω => H ω x ^ q) 2 P) {ι : Type} [Fintype ι] [Nonempty ι]
    (z : ι → ZMod L) (c : ℝ) :
    mse P (fun ω => avg q (H ω)) c ≤ mse P (fun ω => sample (fun i => H ω (z i) ^ q)) c := by
  let A (d : ZMod L) (ω : Ω) := sample (fun i => H ω (z i + d) ^ q)
  have hA (d : ZMod L) : MemLp (A d) 2 P :=
    sample_mem (fun i ω => H ω (z i + d) ^ q) (fun i => hm (z i + d))
  have ma : Measurable (fun h : Surface L => sample (fun i => h (z i) ^ q)) :=
    (Finset.measurable_fun_sum Finset.univ (f := fun i (h : Surface L) => h (z i) ^ q)
      fun i _ => (measurable_pi_apply (z i)).pow_const q).div_const (Fintype.card ι : ℝ)
  have he (d : ZMod L) :
      mse P (A d) c = mse P (fun ω => sample (fun i => H ω (z i) ^ q)) c :=
    ((hs.2.1 d).comp ((ma.sub_const c).pow_const 2)).integral_eq
  have hav : (fun ω => avg q (H ω)) = fun ω => sample (fun d => A d ω) :=
    funext fun ω => (rotation_identity z q (H ω)).symm
  rw [hav]
  exact (mse_sample A hA c).trans (sample_bound _ _ fun d => (he d).le)

end TetrominoDeposition.FiniteRing.Limit
