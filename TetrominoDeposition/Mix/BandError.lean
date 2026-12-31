/-
Le Chen. Proof of L:exit-band, seventh part: the square of the true
height after a short step against the square of the model. B is the bad event, S bounds both
heights about the centre c.
-/
module

public import TetrominoDeposition.Mix.BandModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Mix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {h a b J D : Ω → ℝ} {p q : ℝ}

lemma exp_square {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 2 * Real.exp x := by
  have := Real.quadratic_le_exp_of_nonneg hx
  nlinarith

/-- A square on an event, cut at the level l. -/
lemma square_cut {x l : ℝ} (hx : 0 ≤ x) (u : Prop) [Decidable u] :
    (if u then x ^ 2 else 0) ≤ l ^ 2 * (if u then 1 else 0) +
      2 * Real.exp (-(2 * l)) * Real.exp (3 * x) := by
  have h0 : 0 < 2 * Real.exp (-(2 * l)) * Real.exp (3 * x) := by positivity
  split_ifs
  · rcases le_total x l with h | h
    · nlinarith
    · have h1 := exp_square hx
      have h2 : Real.exp x ≤ Real.exp (-(2 * l)) * Real.exp (3 * x) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      nlinarith [sq_nonneg l]
  · linarith

/-- The two squares at one sample point. -/
lemma square_gap {x y e j s : ℝ} (u : Prop) [Decidable u] (he : 0 ≤ e) (hj : j = 0 ∨ j = 1)
    (hx : |x| ≤ s) (hy : |y| ≤ s) (hxy : ¬u → |x - y| ≤ e * j) :
    |x ^ 2 - y ^ 2| ≤ e * (2 * (j * |y|) + e * j) + if u then s ^ 2 else 0 := by
  have hs : 0 ≤ s := (abs_nonneg x).trans hx
  have hj' : 0 ≤ j := by rcases hj with h | h <;> simp [h]
  have x2 : x ^ 2 ≤ s ^ 2 := by rw [← sq_abs x]; gcongr
  have y2 : y ^ 2 ≤ s ^ 2 := by rw [← sq_abs y]; gcongr
  by_cases hu : u
  · rw [ite_eq_left hu]
    have : 0 ≤ e * (2 * (j * |y|) + e * j) := by positivity
    have : |x ^ 2 - y ^ 2| ≤ s ^ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg y]⟩
    linarith
  · rw [ite_eq_right hu, add_zero]
    have h1 := hxy hu
    have h2 : |x + y| ≤ 2 * |y| + e * j := by
      have : x + y = (x - y) + 2 * y := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]; linarith
    calc |x ^ 2 - y ^ 2| = |x - y| * |x + y| := by rw [← abs_mul]; ring_nf
      _ ≤ (e * j) * (2 * |y| + e * j) := by gcongr
      _ = e * (2 * (j * |y|) + e * j) := by rcases hj with h | h <;> rw [h] <;> ring

/-- The model on the event that the site rings. -/
lemma ring_first (s : StepInput P h a b J D p q) (r c : ℝ) :
    Integrable (fun ω => J ω * |model r h a b J D ω - c|) P ∧
      (∫ ω, J ω * |model r h a b J D ω - c| ∂P) ≤
        p * ((∫ ω, |ringed r h a b ω - c| ∂P) + ∫ ω, |D ω| ∂P) := by
  have i1 : Integrable (fun ω => |ringed r h a b ω - c|) P :=
    (((raised_square s r).sub (memLp_const c)).integrable one_le_two).abs
  have i2 : Integrable (fun ω => |D ω|) P := (s.LD.integrable one_le_two).abs
  obtain ⟨j1, e1⟩ := s.split (φ := fun x => |max (x.1 + r) (max x.2.1 x.2.2) - c|)
    (ψ := fun y => y.1) (by fun_prop) (by fun_prop) i1 s.J_int
  have hi : IndepFun J (fun ω => |D ω|) P := s.apart.comp measurable_id continuous_abs.measurable
  have j2 : Integrable (fun ω => J ω * |D ω|) P := hi.integrable_mul s.J_int i2
  have e2 : (∫ ω, J ω * |D ω| ∂P) = p * ∫ ω, |D ω| ∂P := by
    rw [hi.integral_fun_mul_eq_mul_integral s.mJ.aestronglyMeasurable
      (continuous_abs.measurable.comp s.mD).aestronglyMeasurable, s.ring]
  rw [s.ring] at e1
  have le : ∀ ω, J ω * |model r h a b J D ω - c| ≤
      |ringed r h a b ω - c| * J ω + J ω * |D ω| := by
    intro ω
    unfold model
    rcases s.bit ω with h0 | h0
    · simp [h0]
    · rw [h0, one_mul, one_mul, mul_one, one_mul]
      have : h ω + D ω + (ringed r h a b ω - h ω) - c = (ringed r h a b ω - c) + D ω := by ring
      rw [this]; exact abs_add_le _ _
  have mG : Measurable (model r h a b J D) :=
    (s.mh.add s.mD).add (s.mJ.mul ((raised_meas s r).sub s.mh))
  have i3 : Integrable (fun ω => J ω * |model r h a b J D ω - c|) P := by
    refine (j1.add j2).mono' (s.mJ.mul (continuous_abs.measurable.comp (mG.sub_const c))).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact le ω
    · rcases s.bit ω with h0 | h0 <;> simp [h0]
  refine ⟨i3, (integral_mono i3 (j1.add j2) le).trans (le_of_eq ?_)⟩
  rw [integral_add' j1 j2, e2]
  refine (congrArg (· + _) e1).trans ?_
  change (∫ ω, |ringed r h a b ω - c| ∂P) * p + _ = _
  ring

/-- The square of the true height against that of the model. -/
theorem square_error (s : StepInput P h a b J D p q) {H S : Ω → ℝ} {B : Set Ω} {r c e l A : ℝ}
    (hH : AEStronglyMeasurable H P) (hB : MeasurableSet B) (he : 0 ≤ e)
    (iS : Integrable (fun ω => Real.exp (3 * S ω)) P) (hA : (∫ ω, Real.exp (3 * S ω) ∂P) ≤ A)
    (h1 : ∀ᵐ ω ∂P, |H ω - c| ≤ S ω) (h2 : ∀ᵐ ω ∂P, |model r h a b J D ω - c| ≤ S ω)
    (h3 : ∀ᵐ ω ∂P, ω ∉ B → |H ω - model r h a b J D ω| ≤ e * J ω) :
    MemLp H 2 P ∧
    |(∫ ω, (H ω - c) ^ 2 ∂P) - ∫ ω, (model r h a b J D ω - c) ^ 2 ∂P| ≤
      e * p * (2 * ((∫ ω, |ringed r h a b ω - c| ∂P) + ∫ ω, |D ω| ∂P) + e) +
        l ^ 2 * P.real B + 2 * Real.exp (-(2 * l)) * A := by
  classical
  have iH : Integrable (fun ω => (H ω - c) ^ 2) P := by
    refine (iS.const_mul 2).mono' ((hH.sub aestronglyMeasurable_const).pow 2) ?_
    filter_upwards [h1] with ω k
    have k0 : 0 ≤ S ω := (abs_nonneg _).trans k
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |H ω - c| ^ 2 ≤ S ω ^ 2 := by gcongr
      _ ≤ 2 * Real.exp (S ω) := exp_square k0
      _ ≤ 2 * Real.exp (3 * S ω) := by gcongr; linarith
  have LH : MemLp H 2 P := by
    have := (memLp_two_iff_integrable_sq (hH.sub aestronglyMeasurable_const)).2 iH
    simpa using this.add (memLp_const c)
  refine ⟨LH, ?_⟩
  have iG := (model_square s r c).1
  obtain ⟨iR, eR⟩ := ring_first s r c
  have iB : Integrable (fun ω => if ω ∈ B then (1 : ℝ) else 0) P := by
    refine ((integrable_const (1 : ℝ)).indicator hB).congr (ae_of_all _ fun ω => ?_)
    simp [Set.indicator]
  have eB : (∫ ω, (if ω ∈ B then (1 : ℝ) else 0) ∂P) = P.real B := by
    simpa [Set.indicator] using integral_indicator_one (μ := P) hB
  let F : Ω → ℝ := fun ω => e * (2 * (J ω * |model r h a b J D ω - c|) + e * J ω)
  let U : Ω → ℝ := fun ω => l ^ 2 * (if ω ∈ B then (1 : ℝ) else 0)
  let V : Ω → ℝ := fun ω => 2 * Real.exp (-(2 * l)) * Real.exp (3 * S ω)
  have iF : Integrable F P := ((iR.const_mul 2).add (s.J_int.const_mul e)).const_mul e
  have iU : Integrable U P := iB.const_mul _
  have iV : Integrable V P := iS.const_mul _
  have eF : (∫ ω, F ω ∂P) ≤
      e * p * (2 * ((∫ ω, |ringed r h a b ω - c| ∂P) + ∫ ω, |D ω| ∂P) + e) := by
    have : (∫ ω, F ω ∂P) = e * (2 * (∫ ω, J ω * |model r h a b J D ω - c| ∂P) + e * p) := by
      change (∫ ω, e * (2 * (J ω * |model r h a b J D ω - c|) + e * J ω) ∂P) = _
      rw [integral_const_mul, integral_add (iR.const_mul 2) (s.J_int.const_mul e),
        integral_const_mul, integral_const_mul, s.ring]
    rw [this]
    calc _ ≤ e * (2 * (p * ((∫ ω, |ringed r h a b ω - c| ∂P) + ∫ ω, |D ω| ∂P)) + e * p) := by
          gcongr
      _ = _ := by ring
  rw [← integral_sub iH iG]
  calc |∫ ω, ((H ω - c) ^ 2 - (model r h a b J D ω - c) ^ 2) ∂P|
      ≤ ∫ ω, |(H ω - c) ^ 2 - (model r h a b J D ω - c) ^ 2| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (F + U + V) ω ∂P := by
        refine integral_mono_ae (iH.sub iG).abs ((iF.add iU).add iV) ?_
        filter_upwards [h1, h2, h3] with ω k1 k2 k3
        have k := square_gap (ω ∈ B) he (s.bit ω) k1 k2 (fun hu => by
          rw [sub_sub_sub_cancel_right]; exact k3 hu)
        have k' := square_cut (l := l) ((abs_nonneg _).trans k1) (ω ∈ B)
        change _ ≤ F ω + U ω + V ω
        simp only [F, U, V]
        linarith
    _ = (∫ ω, F ω ∂P) + l ^ 2 * P.real B + 2 * Real.exp (-(2 * l)) * ∫ ω, Real.exp (3 * S ω) ∂P := by
        rw [integral_add' (iF.add iU) iV, integral_add' iF iU]
        rw [show (∫ ω, U ω ∂P) = l ^ 2 * P.real B from (integral_const_mul _ _).trans (by rw [eB]),
          show (∫ ω, V ω ∂P) = 2 * Real.exp (-(2 * l)) * ∫ ω, Real.exp (3 * S ω) ∂P from
            integral_const_mul _ _]
    _ ≤ _ := by gcongr

end TetrominoDeposition.Mix
