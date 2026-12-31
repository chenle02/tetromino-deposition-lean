/-
Le Chen. E:power-random-mean on both sides. For pinned P and Q = repin(shift (−m) P): P(−j) −
A·(−j) = [Q(m−j) − A(m−j)] − [Q m − A m], so the negative-side maximum is at most twice the
positive-side maximum of Q, whose law is ν; A(Q) = A(P) almost surely. Book, Chapter 14 (I6).
-/
module

public import TetrominoDeposition.Speed.RandomMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Ages

universe v

/-- The negative-side maximum of |P(−j) − a·(−j)| over 0 ≤ j ≤ m. -/
def negMax (a : ℝ) (m : ℕ) (P : Profile ℝ) : ℝ :=
  (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
    fun j => |P (-(j:ℤ)) - a * (-(j:ℝ))|

lemma negMax_le (a : ℝ) (m : ℕ) (P : Profile ℝ) (h0 : P 0 = 0) :
    negMax a m P ≤ 2 * posMax a m (repin (shift (-(m:ℤ)) P)) := by
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  set Q := repin (shift (-(m:ℤ)) P)
  have h1 : |Q ((m - j : ℕ) : ℤ) - a * (m - j : ℕ)| ≤ posMax a m Q :=
    Finset.le_sup' (fun i : ℕ => |Q i - a * i|) (Finset.mem_range.2 (by omega))
  have h2 : |Q (m : ℤ) - a * m| ≤ posMax a m Q :=
    Finset.le_sup' (fun i : ℕ => |Q i - a * i|) (Finset.mem_range.2 (by omega))
  have e : P (-(j:ℤ)) - a * (-(j:ℝ)) =
      (Q ((m - j : ℕ) : ℤ) - a * (m - j : ℕ)) - (Q (m : ℤ) - a * m) := by
    simp only [Q, repin, shift]
    rw [Nat.cast_sub hjm, Nat.cast_sub hjm]
    ring_nf
    rw [h0]
    ring
  rw [e]
  have := abs_sub (Q ((m - j : ℕ) : ℤ) - a * (m - j : ℕ)) (Q (m : ℤ) - a * m)
  linarith

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma posMax_aesm {A : Profile ℝ → ℝ} (hA : AEStronglyMeasurable A ν) (m : ℕ) :
    AEStronglyMeasurable (fun P => posMax (A P) m P) ν := by
  have h := Finset.sup'_induction (p := fun g : Profile ℝ → ℝ => AEStronglyMeasurable g ν)
    (Finset.nonempty_range_add_one (n := m)) (fun (j : ℕ) (P : Profile ℝ) => |P j - A P * j|)
    (fun f hf g hg => hf.sup hg)
    (fun (j : ℕ) _ => continuous_abs.comp_aestronglyMeasurable
      ((measurable_pi_apply _).aestronglyMeasurable.sub (hA.mul_const _)))
  refine h.congr (Eventually.of_forall fun P => ?_)
  simp only [posMax, Finset.sup'_apply]

lemma A_shift_neg (hl : SlopeLimit X u ν) {A : Profile ℝ → ℝ} (hinv : (A ∘ shiftMap) =ᵐ[ν] A)
    (n : ℕ) : ∀ᵐ P ∂ν, A (repin (shift (-(n:ℤ)) P)) = A P := by
  have hψ := shiftBy_preserving hl (-(n:ℤ))
  filter_upwards [hψ.quasiMeasurePreserving.ae_eq_comp
    (iterate_invariant (shiftMap_preserving hl) hinv n), hl.2.1] with P h hP0
  have e : shiftMap^[n] (repin (shift (-(n:ℤ)) P)) = P := by
    rw [iterate_repin]
    funext j
    simp only [repin, shift]
    ring_nf
    rw [hP0, sub_zero]
  have h' : A (shiftMap^[n] (repin (shift (-(n:ℤ)) P))) = A (repin (shift (-(n:ℤ)) P)) := h
  rw [e] at h'
  exact h'.symm

/-- The positive-side maximum is integrable: it is at most a finite sum. -/
lemma posMax_integrable (hl : SlopeLimit X u ν) {A : Profile ℝ → ℝ} (hA : Integrable A ν)
    (m : ℕ) : Integrable (fun P => posMax (A P) m P) ν := by
  have hco := slope_coord_integrable hl
  refine Integrable.mono' (g := fun P => ∑ j ∈ Finset.range (m + 1), |P j - A P * j|)
    (integrable_finsetSum _ fun j _ => ((hco _).sub (hA.mul_const _)).abs)
    (posMax_aesm hA.aestronglyMeasurable m) (Eventually.of_forall fun P => ?_)
  have h0 : 0 ≤ posMax (A P) m P := (abs_nonneg _).trans
    (Finset.le_sup' (fun j : ℕ => |P j - A P * j|) (Finset.mem_range.2 (Nat.succ_pos m)))
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact Finset.sup'_le _ _ fun j hj => Finset.single_le_sum
    (f := fun j : ℕ => |P j - A P * j|) (fun _ _ => abs_nonneg _) hj

/-- The negative side of E:power-random-mean. -/
theorem negMax_tendsto (hl : SlopeLimit X u ν) {A : Profile ℝ → ℝ} (hA : Integrable A ν)
    (hinv : (A ∘ shiftMap) =ᵐ[ν] A)
    (hfwd : Tendsto (fun n : ℕ => ∫ P, |(n:ℝ)⁻¹ * (P n - P 0) - A P| ∂ν) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (∫ P, negMax (A P) m P ∂ν) / m) atTop (𝓝 0) := by
  haveI := hl.1
  have hpos := posMax_tendsto hl hA hinv hfwd
  have hnn (m : ℕ) (P : Profile ℝ) : 0 ≤ negMax (A P) m P :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j : ℕ => |P (-(j:ℤ)) - A P * (-(j:ℝ))|)
      (Finset.mem_range.2 (Nat.succ_pos m)))
  have hpn (m : ℕ) (P : Profile ℝ) : 0 ≤ posMax (A P) m P :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j : ℕ => |P j - A P * j|)
      (Finset.mem_range.2 (Nat.succ_pos m)))
  have hbd (m : ℕ) : ∫ P, negMax (A P) m P ∂ν ≤ 2 * ∫ P, posMax (A P) m P ∂ν := by
    have hpi := posMax_integrable hl hA m
    have hψ := shiftBy_preserving hl (-(m:ℤ))
    have hcomp : ∫ P, posMax (A P) m (repin (shift (-(m:ℤ)) P)) ∂ν =
        ∫ P, posMax (A P) m P ∂ν := by
      rw [← integral_comp_preserving hψ (posMax_aesm hA.aestronglyMeasurable m)]
      refine integral_congr_ae ?_
      filter_upwards [A_shift_neg hl hinv m] with P hP
      rw [hP]
    have hci : Integrable (fun P => posMax (A P) m (repin (shift (-(m:ℤ)) P))) ν := by
      have := (hψ.integrable_comp (posMax_aesm hA.aestronglyMeasurable m)).2 hpi
      refine this.congr ?_
      filter_upwards [A_shift_neg hl hinv m] with P hP
      simp only [Function.comp, hP]
    rw [← hcomp, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun P => hnn m P) (hci.const_mul 2) ?_
    filter_upwards [hl.2.1] with P hP0 using negMax_le (A P) m P hP0
  refine squeeze_zero (fun m => div_nonneg (integral_nonneg fun P => hnn m P) (Nat.cast_nonneg m))
    (fun m => ?_) (by simpa using hpos.const_mul 2)
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (hbd m) (Nat.cast_nonneg m)

end TetrominoDeposition.Speed
