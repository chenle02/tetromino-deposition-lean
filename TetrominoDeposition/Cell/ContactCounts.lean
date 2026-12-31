/-
Le Chen. The expected number of counted sites on a contact, as a sum over the sites, and its
measurability in the launch time. Used to integrate a redraw bound given at each fixed launch
time. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementEvents

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementSupply

/-- A contact at allowance c on which the site i is counted. -/
def Counted (i : ℤ) (c : ℝ) (Z : Board) (k : ℤ) (h : Profile ℝ) : Prop :=
  Near Z k h c ∧ ((worth Z h - c : ℝ) : Value) ≤ Z i + (h i : Value)

lemma counted_local (i : ℤ) (c : ℝ) : Local (Counted i c) := by
  intro Z k h h' hs h0 h1 h2
  have hw : worth Z h = worth Z h' := worth_congr fun j hj => (hs j hj).2.1
  refine and_congr (near_local c Z k h h' hs h0 h1 h2) ?_
  by_cases hi : Z i = ⊥
  · simp [hi]
  · rw [hw, (hs i hi).2.1]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {s t : Time}

/-- E[1_E N] at one launch time. -/
def countAt (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (y a : ℤ) (c : ℝ)
    (s : Time) : ℝ≥0∞ :=
  ∫⁻ ω, ({ω | Contact (N ω) (marks (M ω)) t s y a c}.indicator
    (fun ω => (near (N ω) (marks (M ω)) t s y a c : ℝ≥0∞)) ω) ∂P

omit [IsProbabilityMeasure P] in
lemma contactCount_eq (t : Time) (y : ℤ) (p : ℕ) (c : ℝ) :
    contactCount P N M t y p c = ∑' a : ℤ, weight p a *
      ∫⁻ s in Ioc (0:ℝ) (t:ℝ), countAt P N M t y a c s.toNNReal := rfl

/-- The expected count is the sum over the sites of the chance to be counted. -/
theorem count_sum (h : MarkedClocks α P N M) (hst : s ≤ t) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) (c : ℝ) :
    countAt P N M t y a c s = ∑' i : ℤ, ∫⁻ ω, eventInd (Counted i c) N M t y a s ω ∂P := by
  classical
  rw [← lintegral_tsum fun i => event_meas (counted_local i c) h hst y hy a]
  refine lintegral_congr_ae ?_
  filter_upwards [search_event h.1] with ω hω
  have hb := joint_best hω.1 hst (marks (M ω)) y a
  have hf := near_finite hω.1 hst (marks (M ω)) y a c
  by_cases hC : Contact (N ω) (marks (M ω)) t s y a c
  · have hi : ∀ i, eventInd (Counted i c) N M t y a s ω = if i ∈ hf.toFinset then 1 else 0 := by
      intro i
      have : lineEvent (Counted i c) (N ω) (M ω) t s y a ↔ i ∈ hf.toFinset := by
        rw [Finite.mem_toFinset]
        change (Near _ _ _ c ∧ _) ↔ _
        rw [near_contact hω.1 hst, worth_eq hb]
        exact and_iff_right hC
      simp only [eventInd, indicator_apply, mem_ofPred_eq, this, Pi.one_apply]
    rw [indicator_of_mem (show ω ∈ {ω | Contact (N ω) (marks (M ω)) t s y a c} from hC)]
    simp only [hi]
    rw [tsum_eq_sum (s := hf.toFinset) fun i hi => by simp only [hi, ite_false],
      Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞)) fun i hi => by simp only [hi, ite_true]]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, near, ncard_eq_toFinset_card _ hf]
  · rw [indicator_of_notMem (show ω ∉ {ω | Contact (N ω) (marks (M ω)) t s y a c} from hC)]
    symm
    refine tsum_eq_zero_iff.mpr fun i => ?_
    refine indicator_of_notMem (fun hx => hC ?_) _
    exact (near_contact hω.1 hst (marks (M ω)) y a c).mp hx.1

/-- The expected count is measurable in the launch time. -/
theorem count_meas (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) (c : ℝ) :
    AEMeasurable (fun s : ℝ => countAt P N M t y a c s.toNNReal)
      (volume.restrict (Ioc (0:ℝ) (t:ℝ))) := by
  have hm : AEMeasurable (fun s : ℝ => ∑' i : ℤ,
      ∫⁻ ω, eventInd (Counted i c) N M t y a s.toNNReal ω ∂P)
      (volume.restrict (Ioc (0:ℝ) (t:ℝ))) :=
    AEMeasurable.tsum fun i => prob_meas (counted_local i c) h t y hy a
  refine hm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (count_sum h (Real.toNNReal_le_iff_le_coe.mpr hs.2) y hy a c).symm

/-- Integration of a bound given at each fixed launch time and price: nothing
is asked of the left side. -/
theorem integrate_counts (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (hy : 1 ≤ y) (p : ℕ)
    (f : ℤ → ℝ → ℝ≥0∞) (e : ℕ → ℝ≥0∞) (c : ℕ → ℝ)
    (hf : ∀ a, ∀ s ∈ Ioc (0:ℝ) (t:ℝ),
      f a s ≤ ∑' l, e l * countAt P N M t y a (c l) s.toNNReal) :
    ∑' a : ℤ, weight p a * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), f a s ≤
      ∑' l, e l * contactCount P N M t y p (c l) := by
  have h1 : ∀ a, ∫⁻ s in Ioc (0:ℝ) (t:ℝ), f a s ≤
      ∑' l, e l * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), countAt P N M t y a (c l) s.toNNReal := fun a => by
    refine (setLIntegral_mono' measurableSet_Ioc (hf a)).trans (le_of_eq ?_)
    rw [lintegral_tsum fun l => (count_meas h t y hy a (c l)).const_mul _]
    exact tsum_congr fun l => lintegral_const_mul'' _ (count_meas h t y hy a (c l))
  refine (tsum_le_tsum fun a => mul_le_mul_right (h1 a) _).trans (le_of_eq ?_)
  simp only [contactCount_eq, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun l => tsum_congr fun a => by ring

end Competition

end TetrominoDeposition.Cell
