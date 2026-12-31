/-
Le Chen. The clock side of the window cost: the number of rings at a site in (s,t] is at most
the clock increment, and the products of a Poisson increment with a search depth have a mean
bounded uniformly in the site. (M4d′).
-/
module

public import TetrominoDeposition.Speed.WindowPath
public import TetrominoDeposition.Speed.CountMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell

variable {n : Counts}

lemma count_aux (hn : regular n) (a : ℤ) (s : Time) :
    ∀ T : Finset Time, ∀ t, s ≤ t → (∀ u ∈ T, s < u ∧ u ≤ t ∧ ring n a u) →
      n a s + T.card ≤ n a t := by
  intro T
  induction T using Finset.induction_on_max with
  | empty => intro t hst _; simpa using (hn a).2.1 hst
  | insert m T hlt ih =>
    intro t hst hT
    obtain ⟨hsm, hmt, hr⟩ := hT m (Finset.mem_insert_self m T)
    set t' : Time := s ⊔ T.sup id
    have hst' : s ≤ t' := le_sup_left
    have ht'm : t' < m := by
      refine sup_lt_iff.mpr ⟨hsm, ?_⟩
      exact (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hsm)).mpr fun u hu => hlt u hu
    have h1 := ih t' hst' fun u hu => by
      obtain ⟨a1, _, a3⟩ := hT u (Finset.mem_insert_of_mem hu)
      exact ⟨a1, le_trans (Finset.le_sup (f := id) hu) le_sup_right, a3⟩
    have h2 : n a t' ≤ leftLim (n a) m := Monotone.le_leftLim (hn a).2.1 ht'm
    have h3 : n a m = leftLim (n a) m + 1 := ((hn a).2.2.2.2 m hr).1
    have h4 : n a m ≤ n a t := (hn a).2.1 hmt
    have h5 := Finset.card_insert_le m T
    omega

/-- Rings at a site in (s,t] number at most the clock increment. -/
lemma ring_count (hn : regular n) (a : ℤ) {s t : Time} (hst : s ≤ t) :
    (ringTimes hn a s t).card ≤ n a t - n a s := by
  have := count_aux hn a s (ringTimes hn a s t) t hst fun u hu => (mem_ringTimes hn).1 hu
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The second moment of a Poisson variable. -/
lemma poisson_sq_lintegral {X : Ω → ℕ} {r : Time} (h : HasLaw X (poissonMeasure r) P) :
    ∫⁻ ω, (X ω : ℝ≥0∞) * X ω ∂P = (r : ℝ≥0∞) * (r + 1) := by
  have e := size_shift r (fun k => (k : ℝ≥0∞))
  have f := lintegral_map' (measurable_of_countable
    (fun k : ℕ => (k : ℝ≥0∞) * k)).aemeasurable h.aemeasurable
  rw [h.map_eq, e] at f
  have e1 := size_shift r (fun _ => 1)
  simp only [mul_one, lintegral_const, measure_univ] at e1
  rw [← f]
  congr 1
  simp only [Nat.cast_add, Nat.cast_one]
  rw [lintegral_add_right _ measurable_const, e1]
  simp

/-- The mean of a Poisson variable. -/
lemma poisson_lintegral {X : Ω → ℕ} {r : Time} (h : HasLaw X (poissonMeasure r) P) :
    ∫⁻ ω, (X ω : ℝ≥0∞) ∂P = r := by
  have e1 := size_shift r (fun _ => 1)
  simp only [mul_one, lintegral_const, measure_univ] at e1
  have f := lintegral_map' (measurable_of_countable
    (fun k : ℕ => (k : ℝ≥0∞))).aemeasurable h.aemeasurable
  rw [h.map_eq, e1] at f
  simpa using f.symm

/-- The second moment of a search depth, uniformly in its law parameter. -/
lemma depth_sq_lintegral {e : Ω → ℕ → Prop} {a : ℝ} (h : DepthLaw P e a) :
    ∫⁻ ω, (extent (e ω) : ℝ≥0∞) * extent (e ω) ∂P ≤
      ENNReal.ofReal (2 * Real.exp (Real.exp 1 * a)) := by
  obtain ⟨-, -, -, -, hexp⟩ := h
  obtain ⟨hi, hb⟩ := hexp 1
  calc ∫⁻ ω, (extent (e ω) : ℝ≥0∞) * extent (e ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (2 * Real.exp (1 * extent (e ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        have hx : (0 : ℝ) ≤ (extent (e ω) : ℝ) := Nat.cast_nonneg _
        have := Real.quadratic_le_exp_of_nonneg hx
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hx]
        exact ENNReal.ofReal_le_ofReal (by rw [one_mul]; nlinarith)
    _ = ENNReal.ofReal (∫ ω, 2 * Real.exp (1 * extent (e ω)) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hi.const_mul 2)
          (Filter.Eventually.of_forall fun ω => by positivity)).symm
    _ ≤ _ := by
        rw [integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The product of two counts is at most the sum of their squares. -/
lemma mul_le_sq_add (k d : ℕ) : (k : ℝ≥0∞) * d ≤ (k : ℝ≥0∞) * k + (d : ℝ≥0∞) * d := by
  rcases le_total k d with h | h
  · calc (k : ℝ≥0∞) * d ≤ d * d := by gcongr
      _ ≤ _ := le_add_self
  · calc (k : ℝ≥0∞) * d ≤ k * k := by gcongr
      _ ≤ _ := le_self_add

/-- A Poisson increment times a search depth: a bound depending only on the
rate and the depth parameter. -/
lemma count_depth_lintegral {X : Ω → ℕ} {r : Time} (hX : HasLaw X (poissonMeasure r) P)
    {e : Ω → ℕ → Prop} {a : ℝ} (he : DepthLaw P e a) :
    ∫⁻ ω, (X ω : ℝ≥0∞) * extent (e ω) ∂P ≤
      (r : ℝ≥0∞) * (r + 1) + ENNReal.ofReal (2 * Real.exp (Real.exp 1 * a)) := by
  have hm : AEMeasurable (fun ω => (X ω : ℝ≥0∞) * X ω) P :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞) * k)).comp_aemeasurable hX.aemeasurable
  calc ∫⁻ ω, (X ω : ℝ≥0∞) * extent (e ω) ∂P
      ≤ ∫⁻ ω, ((X ω : ℝ≥0∞) * X ω + (extent (e ω) : ℝ≥0∞) * extent (e ω)) ∂P :=
        lintegral_mono fun ω => mul_le_sq_add _ _
    _ = _ + _ := lintegral_add_left' hm _
    _ ≤ _ := by rw [poisson_sq_lintegral hX]; gcongr; exact depth_sq_lintegral he

end TetrominoDeposition.Speed
