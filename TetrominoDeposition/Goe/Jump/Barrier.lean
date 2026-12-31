/-
Le Chen. For the two-sided motion seen from a site b, an upper barrier and a lower barrier on
an interval are negatively correlated. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Harris
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter Topology

namespace TetrominoDeposition.Goe.Jump

/-- Opposed laws, on sets. -/
theorem Opposed.sets {X : Type*} [Preorder X] [MeasurableSpace X] {μ : Measure X} (h : Opposed μ)
    {A A' : Set X} (mA : MeasurableSet A) (mA' : MeasurableSet A') (lo : IsLowerSet A)
    (up : IsUpperSet A') : μ.real (A ∩ A') ≤ μ.real A * μ.real A' := by
  classical
  have i {A : Set X} (mA : MeasurableSet A) : ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ =
      μ.real A := by
    rw [integral_indicator_const _ mA, smul_eq_mul, mul_one]
  have u (A : Set X) (x : X) : A.indicator (fun _ => (1 : ℝ)) x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  have := h (A.indicator fun _ => 1) (A'.indicator fun _ => 1) (measurable_const.indicator mA)
    (measurable_const.indicator mA') (fun x y hxy => ?_) (fun x y hxy => ?_) (u A) (u A')
  · rw [i mA, i mA', ← i (mA.inter mA')] at *
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun x => ?_)) this
    by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ A' <;> simp [h1, h2]
  · by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem (lo hxy hy)]
    · rw [indicator_of_notMem hy]
      exact (u A x).1
  · by_cases hx : x ∈ A'
    · rw [indicator_of_mem hx, indicator_of_mem (up hxy hx)]
    · rw [indicator_of_notMem hx]
      exact (u A' y).1

/-- Sets that decrease to a set at every point. -/
lemma sets_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {A' : Set Ω} (mA : ∀ k, MeasurableSet (A k)) (mA' : MeasurableSet A')
    (sub : ∀ k, A' ⊆ A k) (lim : ∀ ω ∉ A', ∀ᶠ k in atTop, ω ∉ A k) :
    Tendsto (fun k => P.real (A k)) atTop (𝓝 (P.real A')) := by
  have i {A : Set Ω} (mA : MeasurableSet A) : P.real A =
      ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂P := by
    rw [integral_indicator_const _ mA, smul_eq_mul, mul_one]
  rw [i mA']
  simp only [i (mA _)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (measurable_const.indicator (mA k)).aestronglyMeasurable) (integrable_const _)
    (fun k => .of_forall fun ω => ?_) (.of_forall fun ω => ?_)
  · by_cases h : ω ∈ A k <;> simp [h]
  · by_cases h : ω ∈ A'
    · simp only [indicator_of_mem h, indicator_of_mem (sub _ h)]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [lim ω h] with k hk
      rw [indicator_of_notMem hk]

/-- The sites of the grid: b + m / (k+1) and b - m / (k+1). -/
def site (b : ℝ) (k : ℕ) (s : Bool) (m : ℕ) : ℝ := b + cond s 1 (-1) * (m / (k + 1 : ℝ))

/-- A continuous function that is negative somewhere on the interval is negative at a site of
every fine grid. -/
lemma grid_catch {p q b : ℝ} (hpq : p < q) {u : ℝ → ℝ} (hu : Continuous u)
    (h : ∃ x ∈ Icc p q, u x < 0) : ∀ᶠ k : ℕ in atTop,
      ∃ (s : Bool) (m : Fin ((k + 1) ^ 2 + 1)), site b k s m ∈ Icc p q ∧ u (site b k s m) < 0 := by
  obtain ⟨x, hx, ux⟩ := h
  have o : IsOpen {y | u y < 0} := isOpen_lt hu continuous_const
  have hc : x ∈ closure (Ioo p q) := by rwa [closure_Ioo hpq.ne]
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hc _ o ux
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.1 (o.inter isOpen_Ioo) y ⟨hy, hy'⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max (1 / ε) (|y - b|))
  filter_upwards [eventually_ge_atTop k₀] with k hk
  have kk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : 1 / ε < k + 1 := by linarith [le_max_left (1 / ε) |y - b|]
  have k2 : |y - b| < k + 1 := by linarith [le_max_right (1 / ε) |y - b|]
  have k0 : (0 : ℝ) < k + 1 := by positivity
  let m : ℕ := ⌊|y - b| * (k + 1)⌋₊
  have m1 : (m : ℝ) ≤ |y - b| * (k + 1) := Nat.floor_le (by positivity)
  have m2 : |y - b| * (k + 1) < m + 1 := Nat.lt_floor_add_one _
  have m3 : m < (k + 1) ^ 2 + 1 := by
    have : (m : ℝ) < ((k + 1) ^ 2 + 1 : ℕ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  let s : Bool := decide (0 ≤ y - b)
  have near : |site b k s m - y| < ε := by
    have e : y - b = cond s 1 (-1) * |y - b| := by
      by_cases h : 0 ≤ y - b
      · simp [s, h, abs_of_nonneg h]
      · simp only [s, h, decide_false, Bool.cond_false, abs_of_neg (not_le.1 h)]
        ring
    have a : |cond s (1 : ℝ) (-1)| = 1 := by cases s <;> simp
    have : site b k s m - y = cond s 1 (-1) * (m / (k + 1 : ℝ) - |y - b|) := by
      rw [mul_sub, ← e, site]
      ring
    rw [this, abs_mul, a, one_mul, abs_lt]
    have t1 : (m : ℝ) / (k + 1) ≤ |y - b| := (div_le_iff₀ k0).2 m1
    have t2 : |y - b| < m / (k + 1) + 1 / (k + 1) := by
      rw [← add_div, lt_div_iff₀ k0]
      exact m2
    have t3 : 1 / ((k : ℝ) + 1) < ε := (one_div_lt hε k0).1 k1
    constructor <;> linarith
  obtain ⟨g1, g2⟩ := ball (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact near))
  exact ⟨s, ⟨m, m3⟩, Ioo_subset_Icc_self g2, g1⟩

lemma telescope (g : ℕ → ℝ) {n m : ℕ} (h : m ≤ n) :
    ∑ j : Fin n, (if (j : ℕ) < m then g (j + 1) - g j else 0) = g m - g 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then g (j + 1) - g j else 0) n,
    ← Finset.sum_filter, ← Finset.sum_range_sub]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

variable {S : Type} [MeasurableSpace S] {Q : Measure S} {B : S → ℝ → ℝ}
  [IsProbabilityMeasure Q]

/-- The law of the path on a grid, seen from its centre, is opposed. -/
theorem grid_opposed (hB : TwoSidedMotion Q B) (b : ℝ) (k n : ℕ) :
    Opposed (Q.map fun σ (i : Bool × Fin (n + 1)) => B σ (site b k i.1 i.2) - B σ b) := by
  have k0 : (0 : ℝ) < k + 1 := by positivity
  have m := value_measurable hB
  have step (i j : ℕ) (h : i ≤ j) : (i : ℝ) / (k + 1 : ℝ) ≤ j / (k + 1 : ℝ) := by
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    gcongr
  let W : Bool × Fin n → Set ℝ := fun i =>
    if i.1 then Icc (site b k true i.2) (site b k true (i.2 + 1))
    else Icc (site b k false (i.2 + 1)) (site b k false i.2)
  have hs (s : Bool) (i : ℕ) : site b k s i = b + cond s 1 (-1) * (i / (k + 1 : ℝ)) := rfl
  have ind := blocks_independent hB W (fun i => site b k i.1 i.2) (fun ⟨s, i⟩ => by
      have := step i (i + 1) (Nat.le_succ _)
      cases s
      · simp only [W, Bool.false_eq_true, ite_false, mem_Icc, hs, Bool.cond_false]
        constructor <;> linarith
      · simp only [W, ite_true, mem_Icc, hs, Bool.cond_true]
        constructor <;> linarith) fun ⟨s, i⟩ ⟨s', j⟩ hij => by
      have pi : (0 : ℝ) ≤ (i : ℕ) / (k + 1 : ℝ) := by positivity
      have pj : (0 : ℝ) ≤ (j : ℕ) / (k + 1 : ℝ) := by positivity
      cases s <;> cases s' <;>
        simp only [W, Bool.false_eq_true, ite_false, ite_true, mem_Icc, hs, Bool.cond_false,
          Bool.cond_true]
      · have ne : (i : ℕ) ≠ j := fun h => hij (by rw [Fin.ext h])
        rcases Nat.lt_or_gt_of_ne ne with h | h
        · have := step (i + 1) j h
          right; intro x hx y hy; linarith [hx.1, hy.2]
        · have := step (j + 1) i h
          left; intro x hx y hy; linarith [hx.2, hy.1]
      · left; intro x hx y hy; linarith [hx.2, hy.1]
      · right; intro x hx y hy; linarith [hx.1, hy.2]
      · have ne : (i : ℕ) ≠ j := fun h => hij (by rw [Fin.ext h])
        rcases Nat.lt_or_gt_of_ne ne with h | h
        · have := step (i + 1) j h
          left; intro x hx y hy; linarith [hx.2, hy.1]
        · have := step (j + 1) i h
          right; intro x hx y hy; linarith [hx.1, hy.2]
  have hend (i : Bool × Fin n) : site b k i.1 (i.2 + 1 : ℕ) ∈ W i := by
    obtain ⟨s, i⟩ := i
    have := step i (i + 1) (Nat.le_succ _)
    cases s
    · simp only [W, Bool.false_eq_true, ite_false, mem_Icc, hs, Bool.cond_false]
      constructor <;> linarith
    · simp only [W, ite_true, mem_Icc, hs, Bool.cond_true]
      constructor <;> linarith
  let X : Bool × Fin n → S → ℝ := fun i σ =>
    B σ (site b k i.1 (i.2 + 1 : ℕ)) - B σ (site b k i.1 i.2)
  have mX (i) : Measurable (X i) := (m _).sub (m _)
  have indX : iIndepFun X Q :=
    ind.comp (fun i (f : W i → ℝ) => f ⟨_, hend i⟩) fun i => measurable_pi_apply _
  let T : (Bool × Fin n → ℝ) → Bool × Fin (n + 1) → ℝ := fun x i =>
    ∑ j : Fin n, if (j : ℕ) < i.2 then x (i.1, j) else 0
  have mT : Measurable T := by
    refine measurable_pi_iff.2 fun i => Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have T0 : Monotone T := fun x y h i => Finset.sum_le_sum fun j _ => by
    split_ifs
    · exact h _
    · exact le_rfl
  have o := opposed_map (opposed_family mX indX) mT T0
  rw [Measure.map_map mT (measurable_pi_iff.2 mX)] at o
  convert o using 2
  ext σ i
  have t := telescope (fun j => B σ (site b k i.1 j)) (Nat.lt_succ_iff.1 i.2.2)
  have z : site b k i.1 0 = b := by simp [site]
  simp only [z] at t
  exact t.symm

/-- **Opposite barriers**, on two intervals. -/
theorem barriers (hB : TwoSidedMotion Q B) {p q p' q' b : ℝ} (hpq : p < q) (hpq' : p' < q')
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Q.real {σ | (∀ x ∈ Icc p q, B σ x - B σ b ≤ f x) ∧ ∀ x ∈ Icc p' q', g x ≤ B σ x - B σ b} ≤
      Q.real {σ | ∀ x ∈ Icc p q, B σ x - B σ b ≤ f x} *
        Q.real {σ | ∀ x ∈ Icc p' q', g x ≤ B σ x - B σ b} := by
  have m := value_measurable hB
  let ι (k : ℕ) := Bool × Fin ((k + 1) ^ 2 + 1)
  let Z (k : ℕ) (σ : S) (i : ι k) : ℝ := B σ (site b k i.1 i.2) - B σ b
  have mZ (k) : Measurable (Z k) := measurable_pi_iff.2 fun i => (m _).sub (m _)
  let L (k : ℕ) : Set (ι k → ℝ) :=
    ⋂ i, ⋂ _ : site b k i.1 i.2 ∈ Icc p q, {v | v i ≤ f (site b k i.1 i.2)}
  let U (k : ℕ) : Set (ι k → ℝ) :=
    ⋂ i, ⋂ _ : site b k i.1 i.2 ∈ Icc p' q', {v | g (site b k i.1 i.2) ≤ v i}
  have mL (k) : MeasurableSet (L k) := .iInter fun i => .iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) measurable_const
  have mU (k) : MeasurableSet (U k) := .iInter fun i => .iInter fun _ =>
    measurableSet_le measurable_const (measurable_pi_apply _)
  have lo (k) : IsLowerSet (L k) := fun x y h hx => by
    simp only [L, mem_iInter, mem_ofPred_eq] at hx ⊢
    exact fun i hi => (h i).trans (hx i hi)
  have up (k) : IsUpperSet (U k) := fun x y h hx => by
    simp only [U, mem_iInter, mem_ofPred_eq] at hx ⊢
    exact fun i hi => (hx i hi).trans (h i)
  let A := {σ | ∀ x ∈ Icc p q, B σ x - B σ b ≤ f x}
  let A' := {σ | ∀ x ∈ Icc p' q', g x ≤ B σ x - B σ b}
  have sA (k) : A ⊆ Z k ⁻¹' L k := fun σ h => by
    simp only [L, mem_preimage, mem_iInter, mem_ofPred_eq]
    exact fun i hi => h _ hi
  have sA' (k) : A' ⊆ Z k ⁻¹' U k := fun σ h => by
    simp only [U, mem_preimage, mem_iInter, mem_ofPred_eq]
    exact fun i hi => h _ hi
  have lA (σ) (h : σ ∉ A) : ∀ᶠ k in atTop, σ ∉ Z k ⁻¹' L k := by
    simp only [A, mem_ofPred_eq, not_forall, not_le] at h
    obtain ⟨x, hx, lt⟩ := h
    filter_upwards [grid_catch (b := b) hpq (u := fun x => f x - (B σ x - B σ b))
      (hf.sub ((hB.continuous σ).sub continuous_const)) ⟨x, hx, by linarith⟩] with k ⟨s, i, h1, h2⟩
    simp only [L, mem_preimage, mem_iInter, mem_ofPred_eq, not_forall, not_le]
    exact ⟨(s, i), h1, by simp only [Z]; linarith⟩
  have lA' (σ) (h : σ ∉ A') : ∀ᶠ k in atTop, σ ∉ Z k ⁻¹' U k := by
    simp only [A', mem_ofPred_eq, not_forall, not_le] at h
    obtain ⟨x, hx, lt⟩ := h
    filter_upwards [grid_catch (b := b) hpq' (u := fun x => (B σ x - B σ b) - g x)
      (((hB.continuous σ).sub continuous_const).sub hg) ⟨x, hx, by linarith⟩] with k ⟨s, i, h1, h2⟩
    simp only [U, mem_preimage, mem_iInter, mem_ofPred_eq, not_forall, not_le]
    exact ⟨(s, i), h1, by simp only [Z]; linarith⟩
  have eq {A : Set S} {D : ℕ → Set S} (mD : ∀ k, MeasurableSet (D k)) (h : ∀ k, A ⊆ D k)
      (l : ∀ σ ∉ A, ∀ᶠ k in atTop, σ ∉ D k) : MeasurableSet A := by
    have : A = ⋂ k, D k := by
      refine Subset.antisymm (subset_iInter h) fun σ hσ => ?_
      by_contra hn
      obtain ⟨k, hk⟩ := (l σ hn).exists
      exact hk (mem_iInter.1 hσ k)
    rw [this]
    exact .iInter mD
  have t := (sets_limit (P := Q) (fun k => mZ k (mL k)) (eq (fun k => mZ k (mL k)) sA lA) sA lA).mul
    (sets_limit (P := Q) (fun k => mZ k (mU k)) (eq (fun k => mZ k (mU k)) sA' lA') sA' lA')
  refine ge_of_tendsto' t fun k => ?_
  have o := (grid_opposed hB b k ((k + 1) ^ 2)).sets (mL k) (mU k) (lo k) (up k)
  rw [map_measureReal_apply (mZ k) (mL k), map_measureReal_apply (mZ k) (mU k),
    map_measureReal_apply (mZ k) ((mL k).inter (mU k))] at o
  have sub : A ∩ A' ⊆ Z k ⁻¹' (L k ∩ U k) := fun σ h => ⟨sA k h.1, sA' k h.2⟩
  exact (measureReal_mono sub).trans o

end TetrominoDeposition.Goe.Jump
