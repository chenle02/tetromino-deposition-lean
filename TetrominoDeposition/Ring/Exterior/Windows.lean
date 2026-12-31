/-
Le Chen. The m successive windows: one reader of (0,r] for the m window events, and m-fold
independence of readers of disjoint time windows. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Exterior.MergeLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.Exterior

open Graphical Confined Lift FourCover FourSites Crossing

open scoped Classical in
/-- Keep the observations of intervals inside (s,t] and set the others to zero. -/
def trim (s t : Time) (D : Cell.Observation → ℕ) : Cell.Observation → ℕ :=
  fun o => if o.2.1 ≤ o.2.2 ∧ Ioc o.2.1 o.2.2 ⊆ Ioc s t then D o else 0

lemma trim_meas (s t : Time) : Measurable (trim s t) := by
  classical
  refine Measurable.of_eval fun o => ?_
  by_cases h : o.2.1 ≤ o.2.2 ∧ Ioc o.2.1 o.2.2 ⊆ Ioc s t
  · simp only [trim, h, and_self, ↓reduceIte]
    exact measurable_pi_apply o
  · simp only [trim, h, ↓reduceIte]
    exact measurable_const

/-- The reader of a subwindow is the trimmed reader of the whole window. -/
lemma ringData_trim (L : ℕ) {s t r : Time} (ht : t ≤ r) (Y : Cell.ClockField) :
    ringData L univ s t Y = trim s t (ringData L univ 0 r Y) := by
  classical
  funext o
  rcases o with ⟨⟨y, c⟩, a, b⟩
  by_cases h : a ≤ b ∧ Ioc a b ⊆ Ioc s t
  · have h' : Ioc a b ⊆ Ioc 0 r := h.2.trans (Ioc_subset_Ioc bot_le ht)
    simp [trim, ringData, Cell.region, h, h']
  · simp only [trim, h, ↓reduceIte]
    simp only [ringData, Cell.region, mem_univ, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The window ends k·h. -/
def tm (h : Time) (k : ℕ) : Time := (k : Time) * h

lemma tm_mono (h : Time) {k l : ℕ} (hkl : k ≤ l) : tm h k ≤ tm h l :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) bot_le

lemma tm_coe (h : Time) (k : ℕ) : ((tm h k : Time) : ℝ) = k * (h : ℝ) := by
  simp [tm]

lemma tm_sub (h : Time) (k : ℕ) : ((tm h (k+1) : Time) : ℝ) - tm h k = h := by
  rw [tm_coe, tm_coe]
  push_cast
  ring

lemma tm_disj (h : Time) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Ioc (tm h i) (tm h (i+1))) (Ioc (tm h j) (tm h (j+1))) := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact Ioc_disjoint_Ioc_of_le (tm_mono h hlt)
  · exact (Ioc_disjoint_Ioc_of_le (tm_mono h hlt)).symm

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits}

/-- Readers of the m windows are independent: the product formula. -/
lemma windows_prod (hm : MarkedClocks α P N K) (L : ℕ) (h : Time) (m : ℕ)
    (E : Fin m → Set (Cell.Observation → ℕ)) (hE : ∀ j, MeasurableSet (E j)) :
    P.real {ω | ∀ j : Fin m, ringData L univ (tm h j) (tm h (j+1))
        (Cell.fieldOf (N ω) (K ω)) ∈ E j} =
      ∏ j : Fin m, P.real {ω | ringData L univ (tm h j) (tm h (j+1))
        (Cell.fieldOf (N ω) (K ω)) ∈ E j} := by
  classical
  let A : Fin m → Cell.Tag → Set Time := fun j => tagRegion univ (tm h j) (tm h (j+1))
  have hd : ∀ p, Pairwise fun i j => Disjoint (A i p) (A j p) := by
    intro p i j hij
    simp only [A, tagRegion, mem_univ, ↓reduceIte]
    exact tm_disj h (fun e => hij (Fin.ext e))
  have hind := ((Cell.freshRegions α Ω P N K hm).2.1 (Fin m) A hd).2
  have key := hind.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun j => pull L univ ⁻¹' E j) (fun j _ => pull_meas L univ (hE j))
  have hset : ∀ j : Fin m, {ω | ringData L univ (tm h j) (tm h (j+1))
      (Cell.fieldOf (N ω) (K ω)) ∈ E j} =
      (Cell.region (A j) ∘ fun ω => Cell.fieldOf (N ω) (K ω)) ⁻¹' (pull L univ ⁻¹' E j) := by
    intro j
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, A]
    rw [ringData_pull (T := univ) (fun y _ => mem_univ _)]
  have hall : {ω | ∀ j : Fin m, ringData L univ (tm h j) (tm h (j+1))
      (Cell.fieldOf (N ω) (K ω)) ∈ E j} =
      ⋂ j ∈ (Finset.univ : Finset (Fin m)),
        (Cell.region (A j) ∘ fun ω => Cell.fieldOf (N ω) (K ω)) ⁻¹' (pull L univ ⁻¹' E j) := by
    ext ω
    simp only [mem_ofPred_eq, Finset.mem_univ, iInter_true, mem_iInter]
    refine forall_congr' fun j => ?_
    rw [← hset j]
    rfl
  rw [hall, measureReal_def, key, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hset j, measureReal_def]

/-- m window bounds exp(−c) give exp(−m c) for the joint event. -/
lemma prod_exp_le {m : ℕ} (c : ℝ) (f : Fin m → ℝ) (hf : ∀ j, Real.exp (-c) ≤ f j) :
    Real.exp (-(m * c)) ≤ ∏ j, f j := by
  have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin m)))
    (fun _ _ => (Real.exp_pos (-c)).le) (fun j _ => hf j)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul] at this
  rw [show -((m:ℝ) * c) = (m:ℝ) * -c by ring]
  exact this

end TetrominoDeposition.Ring.Exterior
