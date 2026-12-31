/-
Le Chen. Rate change, the grid: on a schedule that contains the ends of the boxes, the number
of launches in the boxes, their size and the time spent in them are sums over the cells of the
schedule, each cell counted as often as boxes cover it. A proper region covers a cell of
positive length at most once. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RateChangeRatio
public import TetrominoDeposition.Cell.Observe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical

variable {t : ℕ → Time} {O : Finset Observation} {K : ℕ}

/-- The launches of the field in the cells of a schedule, for every tag. -/
def cells (t : ℕ → Time) (x : ClockField) (q : Tag × ℕ) : ℕ :=
  increments t (x q.1) q.2

/-- The cell k of the schedule lies in the box. -/
def InBox (t : ℕ → Time) (o : Observation) (k : ℕ) : Prop :=
  o.2.1 ≤ t k ∧ t (k + 1) ≤ o.2.2

open scoped Classical in
/-- The number of boxes at the tag that contain the cell. -/
def cover (t : ℕ → Time) (O : Finset Observation) (q : Tag × ℕ) : ℕ :=
  (O.filter fun o => o.1 = q.1 ∧ InBox t o q.2).card

/-- The ends of the boxes are times of the schedule, at indices below K. -/
def OnGrid (t : ℕ → Time) (O : Finset Observation) (K : ℕ) : Prop :=
  ∀ o ∈ O, ∃ a b, a ≤ b ∧ b ≤ K ∧ t a = o.2.1 ∧ t b = o.2.2

lemma onGrid_exists (ht : Monotone t) (hO : Proper O)
    (hg : ∀ o ∈ O, (∃ a, t a = o.2.1) ∧ ∃ b, t b = o.2.2) : ∃ K, OnGrid t O K := by
  have h : ∀ o, o ∈ O → ∃ a b, a ≤ b ∧ t a = o.2.1 ∧ t b = o.2.2 := by
    intro o ho
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hg o ho
    rcases (hO.1 o ho).eq_or_lt with h | h
    · exact ⟨a, a, le_rfl, ha, ha.trans h⟩
    · refine ⟨a, b, ?_, ha, hb⟩
      by_contra hab
      exact absurd (ht (not_le.mp hab).le) (not_le.mpr (by rw [ha, hb]; exact h))
  choose! a b h using h
  exact ⟨O.sup b, fun o ho => ⟨a o, b o, (h o ho).1, Finset.le_sup ho, (h o ho).2⟩⟩

/-- A proper region covers a cell of positive length at most once. -/
lemma cover_le (hO : Proper O) (q : Tag × ℕ) :
    cover t O q ≤ 1 ∨ t (q.2 + 1) - t q.2 = 0 := by
  classical
  by_contra! h
  obtain ⟨o, ho, o', ho', hne⟩ := Finset.one_lt_card.mp h.1
  simp only [Finset.mem_filter] at ho ho'
  have hlt : t q.2 < t (q.2 + 1) := by
    by_contra hc
    exact h.2 (tsub_eq_zero_of_le (not_lt.mp hc))
  exact Set.disjoint_left.mp (hO.2 o ho.1 o' ho'.1 hne (ho.2.1.trans ho'.2.1.symm))
    ⟨ho.2.2.1.trans_lt hlt, ho.2.2.2⟩ ⟨ho'.2.2.1.trans_lt hlt, ho'.2.2.2⟩

/-- Telescoping over the cells that lie between two times of the schedule. -/
lemma telescope {G : Type*} [AddCommGroup G] (ht : Monotone t) (g : Time → G) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ K) :
    ∑ k ∈ Finset.range K, (if t a ≤ t k ∧ t (k + 1) ≤ t b then g (t (k + 1)) - g (t k) else 0) =
      g (t b) - g (t a) := by
  have tel : ∀ b, a ≤ b → ∑ k ∈ Finset.Ico a b, (g (t (k + 1)) - g (t k)) = g (t b) - g (t a) := by
    intro b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; abel
  have h1 : ∀ k ∈ Finset.range K,
      (if t a ≤ t k ∧ t (k + 1) ≤ t b then g (t (k + 1)) - g (t k) else 0) =
        if a ≤ k ∧ k < b then g (t (k + 1)) - g (t k) else 0 := by
    intro k _
    by_cases h : a ≤ k ∧ k < b
    · rw [ite_eq_left h, ite_eq_left ⟨ht h.1, ht h.2⟩]
    · rw [ite_eq_right h]
      split_ifs with h2
      · have e : t (k + 1) = t k := by
          rcases Nat.lt_or_ge k a with h3 | h3
          · exact le_antisymm ((ht h3).trans h2.1) (ht k.le_succ)
          · exact le_antisymm (h2.2.trans (ht (by omega))) (ht k.le_succ)
        rw [e, sub_self]
      · rfl
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter,
    show (Finset.range K).filter (fun k => a ≤ k ∧ k < b) = Finset.Ico a b by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
  exact tel b hab

open scoped Classical in
/-- A sum over the covered cells, each with its multiplicity, is a sum over
the boxes of the cells in each. -/
lemma cover_sum {R : Type*} [Semiring R] (F : Tag × ℕ → R) :
    ∑ q ∈ O.image (·.1) ×ˢ Finset.range K, (cover t O q : R) * F q =
      ∑ o ∈ O, ∑ k ∈ Finset.range K, if InBox t o k then F (o.1, k) else 0 := by
  classical
  rw [Finset.sum_product]
  simp only [cover, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm (s := O.image (·.1)) (t := Finset.range K)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o ho => ?_
  simp only [ite_and]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ ho)]

lemma count_cells (ht : Monotone t) (hg : OnGrid t O K) {x : ClockField}
    (hx : ∀ p, Monotone (x p)) :
    count O x = ∑ q ∈ O.image (·.1) ×ˢ Finset.range K, cover t O q * cells t x q := by
  have h := cover_sum (t := t) (O := O) (K := K) (R := ℕ) (cells t x)
  simp only [Nat.cast_id] at h
  rw [h, count]
  refine Finset.sum_congr rfl fun o ho => ?_
  obtain ⟨a, b, hab, hb, ea, eb⟩ := hg o ho
  apply Nat.cast_injective (R := ℤ)
  have tl := telescope ht (fun u => (x o.1 u : ℤ)) hab hb
  rw [ea, eb] at tl
  rw [Nat.cast_sub (hx _ (by rw [← ea, ← eb]; exact ht hab)), ← tl, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold InBox
  split_ifs
  · simp only [cells, increments]
    rw [Nat.cast_sub (hx _ (ht k.le_succ))]
  · rfl

lemma size_cells (α : unitInterval) (ht : Monotone t) (hg : OnGrid t O K) :
    size α O = ∑ q ∈ O.image (·.1) ×ˢ Finset.range K,
      (cover t O q : ℝ) * ((intensity α q.1.2 * (t (q.2 + 1) - t q.2) : Time) : ℝ) := by
  rw [cover_sum, size]
  refine Finset.sum_congr rfl fun o ho => ?_
  obtain ⟨a, b, hab, hb, ea, eb⟩ := hg o ho
  have tl := telescope ht (fun u => (u : ℝ)) hab hb
  rw [ea, eb] at tl
  rw [← tl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold InBox
  split_ifs
  · rw [NNReal.coe_mul, NNReal.coe_sub (ht k.le_succ)]
  · rw [mul_zero]

/-- The density is a product over the cells. -/
lemma density_cells (α : unitInterval) (lam : Time) (ht : Monotone t) (hg : OnGrid t O K)
    {x : ClockField} (hx : ∀ p, Monotone (x p)) :
    density α lam O x = ∏ q ∈ O.image (·.1) ×ˢ Finset.range K,
      weight lam (intensity α q.1.2 * (t (q.2 + 1) - t q.2)) (cover t O q) (cells t x q) := by
  unfold weight
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, density, count_cells ht hg hx,
    size_cells α ht hg, Finset.mul_sum, Finset.sum_neg_distrib]

/-- Outside the index set of the grid a cell is uncovered or empty. -/
lemma cover_out (ht : Monotone t) (hg : OnGrid t O K) {q : Tag × ℕ}
    (hq : q ∉ O.image (·.1) ×ˢ Finset.range K) :
    cover t O q = 0 ∨ t (q.2 + 1) - t q.2 = 0 := by
  classical
  by_contra! h
  obtain ⟨o, ho⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
  simp only [Finset.mem_filter] at ho
  obtain ⟨a, b, hab, hb, ea, eb⟩ := hg o ho.1
  have hK : K ≤ q.2 := by
    by_contra hc
    exact hq (Finset.mem_product.mpr
      ⟨ho.2.1 ▸ Finset.mem_image_of_mem _ ho.1, Finset.mem_range.mpr (not_le.mp hc)⟩)
  exact h.2 (tsub_eq_zero_of_le ((ho.2.2.2.trans_eq eb.symm).trans (ht (hb.trans hK))))

lemma cells_zero (ht : Monotone t) {x : ClockField} {q : Tag × ℕ} (h : t (q.2 + 1) - t q.2 = 0) :
    cells t x q = 0 := by
  have e : t (q.2 + 1) = t q.2 := le_antisymm (tsub_eq_zero_iff_le.mp h) (ht q.2.le_succ)
  simp [cells, increments, e]

lemma weight_one (lam r : Time) (n c : ℕ) (h : n = 0 ∨ (r = 0 ∧ c = 0)) :
    weight lam r n c = 1 := by
  rcases h with rfl | ⟨rfl, rfl⟩ <;> simp [weight]

/-- The density as a product over any finite set of cells that contains the
index set of the grid. -/
lemma density_ext (α : unitInterval) (lam : Time) (ht : Monotone t) (hg : OnGrid t O K)
    {x : ClockField} (hx : ∀ p, Monotone (x p)) {U : Finset (Tag × ℕ)}
    (hU : O.image (·.1) ×ˢ Finset.range K ⊆ U) :
    density α lam O x = ∏ q ∈ U,
      weight lam (intensity α q.1.2 * (t (q.2 + 1) - t q.2)) (cover t O q) (cells t x q) := by
  rw [density_cells α lam ht hg hx]
  refine Finset.prod_subset hU fun q _ hq => ?_
  rcases cover_out ht hg hq with h | h
  · exact weight_one _ _ _ _ (Or.inl h)
  · exact weight_one _ _ _ _ (Or.inr ⟨by rw [h, mul_zero], cells_zero ht h⟩)

lemma cells_add (x y : ClockField) (q : Tag × ℕ) (hx : x q.1 (t q.2) ≤ x q.1 (t (q.2 + 1)))
    (hy : y q.1 (t q.2) ≤ y q.1 (t (q.2 + 1))) :
    cells t (x + y) q = cells t x q + cells t y q := by
  simp only [cells, increments, Pi.add_apply]
  omega

open scoped Classical in
/-- The time spent in one box grows over a cell by the length of the cell if
the cell lies in the box, and not at all otherwise. -/
lemma box_step (ht : Monotone t) {o : Observation} (ho : ∃ a b, a ≤ b ∧ t a = o.2.1 ∧ t b = o.2.2)
    (k : ℕ) :
    min (t (k + 1)) o.2.2 - min (t (k + 1)) o.2.1 =
      (min (t k) o.2.2 - min (t k) o.2.1) + if InBox t o k then t (k + 1) - t k else 0 := by
  obtain ⟨a, b, hab, ea, eb⟩ := ho
  have hk := ht k.le_succ
  have hle : o.2.1 ≤ o.2.2 := by rw [← ea, ← eb]; exact ht hab
  unfold InBox
  rcases Nat.lt_or_ge k a with h1 | h1
  · have h2 : t (k + 1) ≤ o.2.1 := ea ▸ ht h1
    rw [min_eq_left (h2.trans hle), min_eq_left h2, min_eq_left ((hk.trans h2).trans hle),
      min_eq_left (hk.trans h2), tsub_self, tsub_self, zero_add]
    split_ifs with h3
    · exact (tsub_eq_zero_of_le (h2.trans h3.1)).symm
    · rfl
  · have h2 : o.2.1 ≤ t k := ea ▸ ht h1
    rcases Nat.lt_or_ge k b with h3 | h3
    · have h4 : t (k + 1) ≤ o.2.2 := eb ▸ ht h3
      rw [min_eq_left h4, min_eq_right (h2.trans hk), min_eq_left (hk.trans h4), min_eq_right h2,
        ite_eq_left ⟨h2, h4⟩]
      exact ((add_comm _ _).trans (tsub_add_tsub_cancel hk h2)).symm
    · have h4 : o.2.2 ≤ t k := eb ▸ ht h3
      rw [min_eq_right (h4.trans hk), min_eq_right (h2.trans hk), min_eq_right h4, min_eq_right h2]
      split_ifs with h5
      · rw [tsub_eq_zero_of_le (h5.2.trans h4), add_zero]
      · rw [add_zero]

lemma elapsed_step (ht : Monotone t) (hg : OnGrid t O K) (p : Tag) (k : ℕ) :
    elapsed O p (t (k + 1)) = elapsed O p (t k) + cover t O (p, k) * (t (k + 1) - t k) := by
  classical
  simp only [elapsed, cover, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o ho => ?_
  obtain ⟨a, b, hab, -, ea, eb⟩ := hg o ho
  by_cases hp : o.1 = p
  · simp only [hp, ite_true, true_and]
    exact box_step ht ⟨a, b, hab, ea, eb⟩ k
  · simp [hp]

end TetrominoDeposition.Cell.Extra
