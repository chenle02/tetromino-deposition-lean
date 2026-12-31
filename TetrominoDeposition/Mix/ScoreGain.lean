/-
Le Chen. The gain of one launch, and the readouts for which
the S launches together gain at least one.
-/
module

public import TetrominoDeposition.Mix.ScoreBond
public import TetrominoDeposition.Mix.ScoreTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U s t : ℝ}

/-- At every profile, one more unit at some site of A gives F at least one more unit.
A maximum of shifted heights has this property; a minimum does not. -/
structure RaiseRead (A : Finset ℤ) (F : Profile ℝ → ℝ) : Prop where
  read : LocalRead A F
  raise : ∀ f, ∃ i ∈ A, F f + 1 ≤ F (siteLaunch 0 (i, false) f)

lemma raise_at (u : ℝ) (i : ℤ) (f : Profile ℝ) : siteLaunch u (i, false) f i = f i + 1 := by
  simpa only [Bool.false_eq_true, ite_false] using at_site u (i, false) f

lemma raise_eq (u v : ℝ) (i : ℤ) : siteLaunch u (i, false) = siteLaunch v (i, false) := by
  funext f j
  by_cases h : j = i
  · rw [h, raise_at, raise_at]
  · rw [off_site h, off_site h]

lemma le_raise (i j : ℤ) (f : Profile ℝ) : f j ≤ siteLaunch 0 (i, false) f j := by
  by_cases h : j = i
  · rw [h, raise_at]; linarith
  · rw [off_site h]

/-- Launches keep the property. -/
lemma RaiseRead.after (hf : RaiseRead A F) (u : ℝ) (p : Tag) :
    RaiseRead (neighbours p A) (F ∘ siteLaunch u p) := by
  refine ⟨hf.read.after u p, fun f => ?_⟩
  obtain ⟨i, hi, h⟩ := hf.raise (siteLaunch u p f)
  suffices ∃ j ∈ neighbours p A, siteLaunch 0 (i, false) (siteLaunch u p f) ≤
      siteLaunch u p (siteLaunch 0 (j, false) f) by
    obtain ⟨j, hj, hle⟩ := this
    exact ⟨j, hj, h.trans (hf.read.mono hle)⟩
  have hm (j : ℤ) : siteLaunch u p f ≤ siteLaunch u p (siteLaunch 0 (j, false) f) :=
    launch_mono u p (fun k => le_raise j k f)
  have key (j : ℤ) (hj : siteLaunch u p f i + 1 ≤
      siteLaunch u p (siteLaunch 0 (j, false) f) i) :
      siteLaunch 0 (i, false) (siteLaunch u p f) ≤
        siteLaunch u p (siteLaunch 0 (j, false) f) := by
    intro k
    by_cases hk : k = i
    · rw [hk, raise_at]; exact hj
    · rw [off_site hk]; exact hm j k
  by_cases hp : i = p.1
  · subst hp
    by_cases hb : p.2
    · simp only [at_site, hb, ite_true] at key
      rcases max_choice (f p.1 + 1) (max (f (p.1 + 1) + u) (f (p.1 - 1) - u)) with q | q
      · refine ⟨p.1, by simp [neighbours, hi], key _ ?_⟩
        rw [q, raise_at]
        exact le_max_left _ _
      · rcases max_choice (f (p.1 + 1) + u) (f (p.1 - 1) - u) with q' | q'
        · refine ⟨p.1 + 1, by simp [neighbours], key _ ?_⟩
          rw [q, q', raise_at]
          exact (by linarith : _ ≤ f (p.1 + 1) + 1 + u).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · refine ⟨p.1 - 1, by simp [neighbours], key _ ?_⟩
          rw [q, q', raise_at]
          exact (by linarith : _ ≤ f (p.1 - 1) + 1 - u).trans
            ((le_max_right _ _).trans (le_max_right _ _))
    · refine ⟨p.1, by simp [neighbours, hi], key _ ?_⟩
      simp only [at_site, hb, Bool.false_eq_true, ite_false]
      exact le_rfl
  · refine ⟨i, by simp [neighbours, hi], key _ ?_⟩
    rw [off_site hp, off_site hp, raise_at]

lemma raise_site (z : ℤ) : RaiseRead {z} (fun f => f z) :=
  ⟨site_readout z, fun f => ⟨z, by simp, (raise_at 0 z f).ge⟩⟩

/-- The mean gain of a launch p. -/
def gain (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (u : ℝ) (F : Profile ℝ → ℝ)
    (t : ℝ) (p : Tag) : ℝ :=
  readMean P N B u (F ∘ siteLaunch u p) t - readMean P N B u F t

lemma gain_nonneg (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hf : LocalRead A F)
    (u t : ℝ) (p : Tag) : 0 ≤ gain P N B u F t p := (mean_gain hf h hα u p t).1

/-- An S launch gains at most one. -/
lemma gain_vertical (h : MarkedClocks α P N B) (hf : LocalRead A F) (u t : ℝ) (i : ℤ) :
    gain P N B u F t (i, false) ≤ 1 := by
  have hi : Integrable (fun ω => F (scoreProfile N B u t ω)) P := hf.test.integrable h u t
  have hj : Integrable (fun ω => F (siteLaunch u (i, false) (scoreProfile N B u t ω))) P :=
    (hf.after u (i, false)).test.integrable h u t
  simp only [gain, readMean, comp_apply]
  rw [← integral_sub hj hi]
  refine (integral_mono (hj.sub hi) (integrable_const (1 : ℝ)) fun ω => ?_).trans_eq (by simp)
  have : F (siteLaunch u (i, false) (scoreProfile N B u t ω)) ≤
      F (fun j => scoreProfile N B u t ω j + 1) := hf.mono fun j => by
    by_cases hj : j = i
    · rw [hj, raise_at]
    · rw [off_site hj]; linarith
  rw [hf.add_const] at this
  exact sub_le_iff_le_add'.mpr this

/-- An E launch gains at most D/√α. -/
lemma gain_sticky (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hf : LocalRead A F)
    (hu : √(α : ℝ) * |u| ≤ U) (t : ℝ) (p : Tag) :
    gain P N B u F t p ≤ stickyGain U / √(α : ℝ) := by
  have hd := Real.sqrt_pos.mpr hα
  let X := sampleScores N (marks ∘ B)
  let b := fun j ω => |bond (X ω) (initialWindow t.toNNReal) u j|
  have hb (j) : Integrable (b j) P := (bond_int (cell_inputs h) _ _ _).abs
  have hh : Integrable (fun ω => 1 + b p.1 ω) P := (integrable_const _).add (hb _)
  have hi : Integrable (fun ω => F (scoreProfile N B u t ω)) P := hf.test.integrable h u t
  have hj : Integrable (fun ω => F (siteLaunch u p (scoreProfile N B u t ω))) P :=
    (hf.after u p).test.integrable h u t
  have hg : gain P N B u F t p ≤ ∫ ω, 1 + b p.1 ω + b (p.1 - 1) ω ∂P := by
    simp only [gain, readMean, comp_apply]
    rw [← integral_sub hj hi]
    refine integral_mono (hj.sub hi) (hh.add (hb _)) fun ω => ?_
    have := hf.mono (launch_cost (X ω) u t p)
    rw [hf.add_const] at this
    exact sub_le_iff_le_add'.mpr this
  rw [integral_add hh (hb _), integral_add (integrable_const _) (hb _), integral_const,
    probReal_univ, one_smul] at hg
  rw [le_div_iff₀ hd]
  have h₁ := bond_sqrt h hα t.toNNReal p.1 u
  have h₂ := bond_sqrt h hα t.toNNReal (p.1 - 1) u
  have h₃ : √(α : ℝ) ≤ 1 := Real.sqrt_le_one.mpr α.2.2
  have := mul_le_mul_of_nonneg_left hg hd.le
  simp only [b, X] at this
  unfold stickyGain
  linarith

/-- The S launches at the sites of A gain at least one together. -/
lemma gain_sum (h : MarkedClocks α P N B) (hf : RaiseRead A F) (u t : ℝ) :
    1 ≤ ∑ i ∈ A, gain P N B u F t (i, false) := by
  have hi : Integrable (fun ω => F (scoreProfile N B u t ω)) P :=
    hf.read.test.integrable h u t
  have hj (i : ℤ) : Integrable (fun ω =>
      F (siteLaunch u (i, false) (scoreProfile N B u t ω))) P :=
    (hf.read.after u (i, false)).test.integrable h u t
  have hg (i : ℤ) : Integrable (fun ω => F (siteLaunch u (i, false) (scoreProfile N B u t ω)) -
      F (scoreProfile N B u t ω)) P := (hj i).sub hi
  have e : ∑ i ∈ A, gain P N B u F t (i, false) = ∫ ω, ∑ i ∈ A,
      (F (siteLaunch u (i, false) (scoreProfile N B u t ω)) -
        F (scoreProfile N B u t ω)) ∂P := by
    rw [integral_finsetSum _ fun i _ => hg i]
    exact Finset.sum_congr rfl fun i _ => (integral_sub (hj i) hi).symm
  rw [e]
  refine (by simp : (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P).trans_le
    (integral_mono (integrable_const _)
      (integrable_finsetSum _ fun i _ => hg i) fun ω => ?_)
  obtain ⟨i, hiA, hr⟩ := hf.raise (scoreProfile N B u t ω)
  rw [raise_eq 0 u] at hr
  refine (by linarith : (1 : ℝ) ≤ F (siteLaunch u (i, false) (scoreProfile N B u t ω)) -
    F (scoreProfile N B u t ω)).trans (Finset.single_le_sum
      (f := fun i => F (siteLaunch u (i, false) (scoreProfile N B u t ω)) -
        F (scoreProfile N B u t ω)) (fun j _ => ?_) hiA)
  exact sub_nonneg.mpr (hf.read.mono (launch_increases _ _ _))

omit [IsProbabilityMeasure P] in
lemma generator_sum (u : ℝ) (F : Profile ℝ → ℝ) (t : ℝ) :
    localGenerator α u A (fun G => readMean P N B u G t) F =
      ∑ p ∈ tags A, (intensity α p.2 : ℝ) * gain P N B u F t p := rfl

/-- The mean at one site moves at speed between 1-α and 1-α+D√α. -/
lemma mean_window (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ))
    (hu : √(α : ℝ) * |u| ≤ U) (z : ℤ) (hs : 0 ≤ s) (hst : s ≤ t) :
    let m := readMean P N B u (fun f => f z)
    (1 - α) * (t - s) ≤ m t - m s ∧
      m t - m s ≤ (1 - α + stickyGain U * √(α : ℝ)) * (t - s) := by
  intro m
  have hd := Real.sqrt_pos.mpr hα
  obtain ⟨hm, -, -⟩ := scoreGenerator α hα Ω P N B h u {z} _ (site_readout z)
  have hg (x : ℝ) : localGenerator α u {z} (fun G => readMean P N B u G x) (fun f => f z) =
      α * gain P N B u (fun f => f z) x (z, true) +
        (1 - α) * gain P N B u (fun f => f z) x (z, false) := by
    rw [localGenerator, Finset.sum_product, Finset.sum_singleton, Fintype.sum_bool,
      (intensity_values α).1, (intensity_values α).2]
    rfl
  have h₁ (x : ℝ) : gain P N B u (fun f => f z) x (z, false) = 1 :=
    le_antisymm (gain_vertical h (site_readout z) u x z)
      (by simpa using gain_sum h (raise_site z) u x)
  have h₂ (x : ℝ) := gain_nonneg h hα (site_readout z) u x (z, true)
  have h₃ (x : ℝ) := gain_sticky h hα (site_readout z) hu x (z, true)
  have e : (α : ℝ) * (stickyGain U / √(α : ℝ)) = stickyGain U * √(α : ℝ) := by
    nth_rewrite 1 [← Real.mul_self_sqrt hα.le]
    field_simp
  constructor
  · have := slope_duration (f := fun x => -m x) (D := -(1 - (α : ℝ))) hm.1.neg
      (fun x hx => (hm.2 x hx).2.neg) (fun x _ => ?_) hs hst
    · linarith
    · rw [hg, h₁]
      linarith [mul_nonneg hα.le (h₂ x)]
  · refine slope_duration hm.1 (fun x hx => (hm.2 x hx).2) (fun x _ => ?_) hs hst
    rw [hg, h₁]
    linarith [mul_le_mul_of_nonneg_left (h₃ x) hα.le]

end TetrominoDeposition.Mix
