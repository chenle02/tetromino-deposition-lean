/-
Le Chen. The best height in a window of L sites, on a ring of M sites, grows at least at the
speed of the ring of L sites. For T:ring-sign, the bound by the line: Book, Chapter 13. The
scores start from zero on the window and far below zero elsewhere.
-/
module

public import TetrominoDeposition.Ring.Sign.Rates
public import TetrominoDeposition.Ring.PoissonMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring.Sign

open Graphical EveryJar

variable {L M : ℕ} {μ : Measure Mark}

lemma wider (ha : Admissible L μ) (h : L ≤ M) : Admissible M μ :=
  ⟨ha.1.trans h, fun g hg => (ha.2 g hg).trans_le h⟩

/-- Zero on the sites 0, ..., L-1 and -C elsewhere. -/
def well (L C M : ℕ) (x : ZMod M) : ℤ := if x.val < L then 0 else -C

lemma well_cut [NeZero M] (C : ℕ) : Cut ((M:ℤ)-1) (well L C M) (well L C (M+1)) 0 := by
  intro x h₁ h₂
  have e₁ : ((x : ZMod M).val : ℤ) = x := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  have e₂ : ((x : ZMod (M+1)).val : ℤ) = x := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
  have : (x : ZMod M).val < L ↔ (x : ZMod (M+1)).val < L := by omega
  simp only [well, this, add_zero, le_refl]

variable [IsProbabilityMeasure μ]

theorem window_linear (hc : CutChoice) [NeZero L] (ha : Admissible L μ) (C : ℕ) (hM : L ≤ M) :
    ∀ [NeZero M] (n : ℕ), siteSpeed L μ / M * n ≤ bestMean μ (well L C M) n := by
  induction M, hM using Nat.le_induction with
  | base =>
    intro _ n
    have e : well L C L = 0 := funext fun x => by simp [well, ZMod.val_lt x]
    rw [e, siteSpeed_eq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))]
    exact flat_linear ha n
  | succ M hM ih =>
    intro _ n
    have : NeZero M := ⟨by have := ha.1; omega⟩
    have := (best_step hc (wider ha hM) (wider ha (by omega)) (well_cut (L := L) C)
      (fun n => ih n) n).1
    refine le_trans (le_of_eq ?_) this
    have hm : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    push_cast
    field_simp

/-- The best height on the sites 0, ..., L-1. -/
def front (L : ℕ) [NeZero L] (p : Surface M) : ℝ :=
  (Finset.range L).sup' ⟨0, Finset.mem_range.mpr (NeZero.pos L)⟩ fun i => p (i : ZMod M)

lemma le_front [NeZero L] (p : Surface M) {i : ℕ} (h : i < L) : p (i : ZMod M) ≤ front L p :=
  Finset.le_sup' (fun i : ℕ => p (i : ZMod M)) (Finset.mem_range.mpr h)

lemma front_le [NeZero L] {p : Surface M} {t : ℝ} :
    front L p ≤ t ↔ ∀ i < L, p (i : ZMod M) ≤ t :=
  (Finset.sup'_le_iff _ _).trans (by simp only [Finset.mem_range])

lemma run_bounds (hM : 3 ≤ M) {w : List (Letter M)} (hw : Fits w) (x : ZMod M) :
    0 ≤ run w 0 x ∧ run w 0 x ≤ 4 * (w.length : ℝ) := by
  have h := (wordDynamics hM).2.2.2 w hw 0
  exact ⟨h.1 x, h.2.1 x⟩

lemma front_bounds [NeZero L] (hM : 3 ≤ M) {w : List (Letter M)} (hw : Fits w) :
    0 ≤ front L (run w 0) ∧ front L (run w 0) ≤ 4 * (w.length : ℝ) :=
  ⟨(run_bounds hM hw _).1.trans (le_front _ (NeZero.pos L)),
    front_le.mpr fun _ _ => (run_bounds hM hw _).2⟩

theorem front_linear (hc : CutChoice) [NeZero L] [NeZero M] (ha : Admissible L μ) (hM : L ≤ M)
    (n : ℕ) : siteSpeed L μ / M * n ≤ ∫ z, front L (height z n) ∂streamLaw M μ := by
  have h := letters_iid M μ
  refine (window_linear hc ha (4*n) hM n).trans
    (integral_mono_ae (best_int _ n) (prefix_integrable h n (front L)) ?_)
  filter_upwards [h.fits_ae (wider ha hM)] with z hz
  refine peak_le.mpr fun x => ?_
  have hb := run_bounds (ha.1.trans hM) (hz n)
  simp only [List.length_map, List.length_range] at hb
  by_cases hx : x.val < L
  · have := le_front (height z n) hx
    simpa [well, hx] using this
  · have h₁ := (hb x).2
    have h₂ := (hb ((0:ℕ) : ZMod M)).1.trans (le_front (height z n) (NeZero.pos L))
    simp only [well, hx, ite_false]
    push_cast
    unfold height at h₂ ⊢
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter M} {T : Ω → ℕ} {t : ℝ≥0}

/-- Read a word at an independent Poisson count. -/
lemma time_mean [NeZero M] (ha : Admissible M μ) (hz : IID P (letterLaw M μ) Z)
    (mt : Measurable T) (ht : HasLaw T (poissonMeasure (M * t)) P) (hi : IndepFun T Z P)
    (F : List (Letter M) → ℝ) (hF : ∀ w, Fits w → |F w| ≤ 4 * (w.length : ℝ)) :
    Integrable (fun ω => F (past (Z ω) (T ω))) P ∧
      Integrable (fun n : ℕ => ∫ z, F (past z n) ∂streamLaw M μ) (poissonMeasure (M * t)) ∧
      ∫ ω, F (past (Z ω) (T ω)) ∂P =
        ∫ n : ℕ, (∫ z, F (past z n) ∂streamLaw M μ) ∂poissonMeasure (M * t) := by
  let G : ℕ × Stream M → ℝ := fun p => F (past p.2 p.1)
  have mG : Measurable G := measurable_from_prod_countable_right fun n =>
    past_meas (W := fun z : Stream M => z) measurable_id F n
  have hl : HasLaw (fun ω => (T ω, Z ω)) ((poissonMeasure (M * t)).prod (streamLaw M μ)) P :=
    hi.hasLaw_prod ht hz.stream
  have it : Integrable (fun ω => (T ω : ℝ)) P := (poisson_memLp mt ht).integrable one_le_two
  have i₁ : Integrable (fun ω => F (past (Z ω) (T ω))) P := by
    refine (it.const_mul 4).mono' (mG.comp (mt.prodMk hz.1)).aestronglyMeasurable ?_
    filter_upwards [hz.fits_ae ha] with ω hω
    have := hF (past (Z ω) (T ω)) (hω (T ω))
    rwa [past_length] at this
  have i₂ : Integrable G ((poissonMeasure (M * t)).prod (streamLaw M μ)) := by
    rw [← hl.map_eq]
    exact (integrable_map_measure mG.aestronglyMeasurable hl.aemeasurable).mpr i₁
  refine ⟨i₁, i₂.integral_prod_left, ?_⟩
  have := hl.integral_comp mG.aestronglyMeasurable
  rw [integral_prod _ i₂] at this
  exact this

theorem front_time (hc : CutChoice) [NeZero L] [NeZero M] (ha : Admissible L μ) (hM : L ≤ M)
    (hz : IID P (letterLaw M μ) Z) (mt : Measurable T)
    (ht : HasLaw T (poissonMeasure (M * t)) P) (hi : IndepFun T Z P) :
    Integrable (fun ω => front L (height (Z ω) (T ω))) P ∧
      siteSpeed L μ * t ≤ ∫ ω, front L (height (Z ω) (T ω)) ∂P := by
  have h3 : 3 ≤ M := ha.1.trans hM
  obtain ⟨i₁, i₂, e⟩ := time_mean (wider ha hM) hz mt ht hi (fun w => front L (run w 0))
    fun w hw => by
      have := front_bounds (L := L) h3 hw
      rw [abs_of_nonneg this.1]
      exact this.2
  refine ⟨i₁, ?_⟩
  have law : HasLaw (id : ℕ → ℕ) (poissonMeasure (M * t)) (poissonMeasure (M * t)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hm : ∫ n : ℕ, (n:ℝ) ∂poissonMeasure (M * t) = M * t := by
    have := poisson_mean measurable_id law
    simpa using this
  have hn : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure (M * t)) :=
    (poisson_memLp measurable_id law).integrable one_le_two
  have hM₀ : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  calc siteSpeed L μ * t = ∫ n : ℕ, siteSpeed L μ / M * n ∂poissonMeasure (M * t) := by
        rw [integral_const_mul, hm]; field_simp
    _ ≤ ∫ n : ℕ, (∫ z, front L (run (past z n) 0) ∂streamLaw M μ) ∂poissonMeasure (M * t) :=
        integral_mono (hn.const_mul _) i₂ fun n => front_linear hc ha hM n
    _ = _ := e.symm

end TetrominoDeposition.Ring.Sign
