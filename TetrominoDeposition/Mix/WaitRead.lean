/-
Le Chen. The test of a short wait reads one box. This puts
`waitFails` in the form of a local test, as `FailedTouch` needs it.
-/
module

public import TetrominoDeposition.Mix.WaitTest
public import TetrominoDeposition.Mix.FailedTouchTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

/-- The test of the S count, read from one site of the box. For α ≥ 1/2 a mark is a change of the
noise other than the drift. -/
def noiseRead (α drift κ : ℝ) (r : Time) : Set (Time → ℕ × ℝ) :=
  if 1/2 ≤ α then {f | (f r).2 - (f (r - κ).toNNReal).2 ≠ -(drift * κ)}
  else {f | ∃ n j : ℕ, j ≤ 2 ^ n ∧ 4 < |(f r).2 - (f (waitGrid (κ/2).toNNReal r n j)).2|}

lemma noiseRead_meas (α drift κ : ℝ) (r : Time) : MeasurableSet (noiseRead α drift κ r) := by
  have hm (t : Time) : Measurable fun f : Time → ℕ × ℝ => (f t).2 :=
    measurable_snd.comp (measurable_pi_apply t)
  unfold noiseRead
  split_ifs
  · exact (measurableSet_eq_fun ((hm _).sub (hm _)) measurable_const).compl
  · simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun j => ?_
    exact (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hm _).sub (hm _))))

/-- The whole wait test, read from the box around i. -/
def waitRead (α drift κ : ℝ) (R r : Time) (i : ℤ) : Set (closeSites i R → Time → ℕ × ℝ) :=
  {f | (∃ z : closeSites i R, |(z:ℤ) - i| ≤ 4 ∧ (f z (r - κ).toNNReal).1 ≠ (f z r).1) ∨
    ∃ z : closeSites i R, ((z:ℤ) = i ∨ (z:ℤ) = i + 1) ∧ f z ∈ noiseRead α drift κ r}

lemma waitRead_meas (α drift κ : ℝ) (R r : Time) (i : ℤ) :
    MeasurableSet (waitRead α drift κ R r i) := by
  have hm (z : closeSites i R) (t : Time) : Measurable fun f : closeSites i R → Time → ℕ × ℝ =>
      (f z t).1 := measurable_fst.comp ((measurable_pi_apply t).comp (measurable_pi_apply z))
  unfold waitRead
  rw [ofPred_or]
  refine MeasurableSet.union ?_ ?_
  · simp only [ofPred_exists, ofPred_and]
    refine MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter ?_
    exact (measurableSet_eq_fun (hm z _) (hm z _)).compl
  · simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter
      ((noiseRead_meas α drift κ r).preimage (measurable_pi_apply z))

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {κ : ℝ} {R r : Time}

lemma box_read {Z : Set ℤ} {A : Time} {t : Time} (h1 : A ≤ t) (h2 : t ≤ r) (ω : S) (z : Z) :
    boxInput (eClocks X) (sNoise X) Z A r ω z t =
      (eClocks X ω z t - eClocks X ω z A,sNoise X ω z t - sNoise X ω z A) := by
  unfold boxInput clampTime
  rw [max_eq_right h1, min_eq_left h2]

/-- At one site the read test is the test of the S count, almost surely. -/
lemma noise_read_iff (hκ : 0 < κ) (hκR : κ ≤ R) (hr : κ ≤ r) {Z : Set ℤ} :
    ∀ᵐ ω ∂X.law, ∀ z : Z, boxInput (eClocks X) (sNoise X) Z (r - R) r ω z ∈
      noiseRead X.α X.drift κ r ↔ ω ∈ noiseFails X κ r z := by
  have hd := unit_pos X
  have hs : ((r - κ).toNNReal : ℝ) = r - κ := Real.coe_toNNReal _ (by linarith)
  have hs2 : (r - κ).toNNReal ≤ r := by rw [← NNReal.coe_le_coe, hs]; linarith
  have hs1 : r - R ≤ (r - κ).toNNReal := by
    rw [← NNReal.coe_le_coe, hs]
    rcases le_total R r with h | h
    · rw [NNReal.coe_sub h]; linarith
    · rw [tsub_eq_zero_of_le h, NNReal.coe_zero]; linarith
  have hb : ((κ/2).toNNReal : ℝ) = κ/2 := Real.coe_toNNReal _ (by linarith)
  have hbr : (κ/2).toNNReal ≤ r := by rw [← NNReal.coe_le_coe, hb]; linarith
  filter_upwards [(Bridge.noise_law X).cadlag] with ω hω z
  unfold noiseRead noiseFails
  split_ifs with ha
  · change _ ≠ _ ↔ _ ≠ _
    rw [box_read X tsub_le_self le_rfl, box_read X hs1 hs2]
    refine not_congr ?_
    simp only [sNoise, hs]
    constructor
    · intro h
      have h1 : X.d * ((Cell.stream false (X.N ω) (X.B ω) z (X.physical r) : ℝ) -
          Cell.stream false (X.N ω) (X.B ω) z (X.physical (r - κ))) = 0 := by linarith
      have h2 := (mul_eq_zero.1 h1).resolve_left hd.ne'
      exact_mod_cast (sub_eq_zero.1 h2).symm
    · intro h
      rw [h]
      ring
  · have grid (n j : ℕ) (hj : j ≤ 2^n) : r - (κ/2).toNNReal ≤ waitGrid (κ/2).toNNReal r n j ∧
        waitGrid (κ/2).toNNReal r n j ≤ r := by
      refine ⟨tsub_le_tsub_left (mul_le_of_le_one_right (zero_le) ?_) _,tsub_le_self⟩
      rw [div_le_one (by positivity)]
      exact_mod_cast hj
    have hA : r - R ≤ r - (κ/2).toNNReal := tsub_le_tsub_left (by
      rw [← NNReal.coe_le_coe, hb]; linarith) _
    constructor
    · rintro ⟨n,j,hj,h⟩
      obtain ⟨g1,g2⟩ := grid n j hj
      rw [box_read X tsub_le_self le_rfl, box_read X (hA.trans g1) g2] at h
      refine ⟨waitGrid (κ/2).toNNReal r n j,?_,NNReal.coe_le_coe.2 g2,?_⟩
      · have := NNReal.coe_le_coe.2 g1
        rwa [NNReal.coe_sub hbr, hb] at this
      · simpa only [Real.toNNReal_coe, sub_sub_sub_cancel_right] using h
    · rintro ⟨t,h1,h2,h3⟩
      rw [Real.toNNReal_coe] at h3
      obtain ⟨n,j,hj,h⟩ := leaves_grid (W := sNoise X) (b := (κ/2).toNNReal) (hω z)
        (Real.toNNReal_pos.2 (by linarith)) (by rw [hb]; exact h1) (NNReal.coe_le_coe.1 h2) h3
      obtain ⟨g1,g2⟩ := grid n j hj
      refine ⟨n,j,hj,?_⟩
      rw [box_read X tsub_le_self le_rfl, box_read X (hA.trans g1) g2]
      simpa only [sub_sub_sub_cancel_right] using h

/-- **The wait test reads the box of radius R ≥ 4.** Almost surely, at every site at once. -/
theorem wait_read (hκ : 0 < κ) (hκR : κ ≤ R) (hR : 4 ≤ R) (hr : κ ≤ r) :
    ∀ᵐ ω ∂X.law, ∀ i : ℤ,
      ω ∈ boxFails X R r (waitRead X.α X.drift κ R r) i ↔ ω ∈ waitFails X κ r i := by
  have hR' : (4:ℝ) ≤ R := by exact_mod_cast hR
  have hs : ((r - κ).toNNReal : ℝ) = r - κ := Real.coe_toNNReal _ (by linarith)
  have hs2 : (r - κ).toNNReal ≤ r := by rw [← NNReal.coe_le_coe, hs]; linarith
  have hs1 : r - R ≤ (r - κ).toNNReal := by
    rw [← NNReal.coe_le_coe, hs]
    rcases le_total R r with h | h
    · rw [NNReal.coe_sub h]; linarith
    · rw [tsub_eq_zero_of_le h, NNReal.coe_zero]; linarith
  filter_upwards [ae_all_iff.2 fun i : ℤ => noise_read_iff X hκ hκR hr (Z := closeSites i R),
    Bridge.tick_paths X] with ω hω mono i
  have hE (z : ℤ) : Monotone (eClocks X ω z) := by
    have h := (mono true z).2.1
    intro s t hst
    have := h hst
    simp only [Bridge.tick, ← Bridge.clock_eq] at this
    exact this
  have near (z : ℤ) (h : |z - i| ≤ 4) : z ∈ closeSites i R := by
    have : |((z - i : ℤ) : ℝ)| ≤ 4 := by exact_mod_cast h
    change |(z:ℝ) - i| ≤ R
    push_cast at this
    linarith
  change (_ ∨ _) ↔ (_ ∨ (_ ∨ _))
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨z,hz,h⟩
      refine ⟨z,hz,fun e => h ?_⟩
      rw [box_read X tsub_le_self le_rfl, box_read X hs1 hs2]
      rw [Real.toNNReal_coe] at e
      simp only [e]
    · rintro ⟨z,hz,h⟩
      refine ⟨⟨z,near z hz⟩,hz,fun e => h ?_⟩
      rw [box_read X tsub_le_self le_rfl, box_read X hs1 hs2] at e
      rw [Real.toNNReal_coe]
      have h1 := hE z hs1
      have h2 := hE z hs2
      simp only at e
      omega
  · constructor
    · rintro ⟨z,hz | hz,h⟩
      · exact Or.inl (hz ▸ (hω i z).1 h)
      · exact Or.inr (hz ▸ (hω i z).1 h)
    · rintro (h | h)
      · exact ⟨⟨i,near i (by simp)⟩,Or.inl rfl,(hω i _).2 h⟩
      · exact ⟨⟨i+1,near (i+1) (by simp)⟩,Or.inr rfl,(hω i _).2 h⟩

end TetrominoDeposition.Mix
