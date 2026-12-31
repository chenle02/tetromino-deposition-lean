/-
Le Chen. The balance of the jumps at one clock point: off the tie prices, the positive
jumps of the E launches, summed over all sites, are the negative ones plus the price density;
for the S launches the two sums are equal.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.JumpMean
public import TetrominoDeposition.Exchange.PriceIdentity.SiteTies

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- Positive parts are negative parts plus the total, when the total is nonnegative. -/
lemma sum_ofReal_split {ι : Type*} (S : Finset ι) (x : ι → ℝ) (h : 0 ≤ ∑ i ∈ S, x i) :
    ∑ i ∈ S, ENNReal.ofReal (x i) =
      ∑ i ∈ S, ENNReal.ofReal (-x i) + ENNReal.ofReal (∑ i ∈ S, x i) := by
  have e : ∀ y : ℝ, ENNReal.ofReal y = ENNReal.ofReal (max y 0) := fun y => by
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy, ENNReal.ofReal_of_nonpos hy, ENNReal.ofReal_zero]
    · rw [max_eq_left hy]
  have h1 : ∑ i ∈ S, max (x i) 0 = ∑ i ∈ S, max (-x i) 0 + ∑ i ∈ S, x i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (x i) 0 with hy | hy
    · rw [max_eq_right hy, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hy, max_eq_right (by linarith)]; ring
  simp only [e (x _), e (-x _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => le_max_right _ _) h, h1]

section Point
variable {n : Counts} {b : Bits} {r hor : Time} {l : Ordered.Offers} {bp : ℝ}

lemma fArr_support_bxG (hn : good n) (hr : r ≤ hor) (y : ℤ)
    (hy : fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp y ≠ ⊥) :
    y ∈ gConeBox n hor l := by
  by_contra h
  exact hy (fArr_eq_bot_of_not_mem_gConeBox' hn hr l bp h)

lemma shift_support_bxG (hn : good n) (hr : r ≤ hor) (y : ℤ)
    (hy : PriceSample.shiftArr (fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp)
      (labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp) y ≠ ⊥) :
    y ∈ bxG n hor l :=
  shiftArr_mem_box_fin (fArr_support_bxG hn hr) hy

/-- Off the tie prices the price set of a column is the boundary of the labels there. -/
lemma mem_priceSet_iff (hbp : bp ∉ tiePrices l) (t : ℝ) (z : ℤ) :
    bp ∈ PriceSample.priceSet n b r hor l (t, z) ↔
      labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp z = some true ∧
        labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp (z + 1) =
          some false := by
  have hfalse : ∀ y, labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp y =
      some false ↔ PriceSample.dA n b r hor l y <
        PriceSample.dJ n b r hor l y + (bp : WithBot ℝ) := by
    intro y
    unfold labOf labVal
    by_cases h1 : max (PriceSample.dA n b r hor l y)
        (PriceSample.dJ n b r hor l y + (bp : WithBot ℝ)) = ⊥
    · have h2 := ((wb_max_eq_bot_iff _ _).1 h1).2
      simp [h2]
    · by_cases h2 : PriceSample.dA n b r hor l y <
          PriceSample.dJ n b r hor l y + (bp : WithBot ℝ) <;> simp [h1, h2]
  constructor
  · rintro ⟨h1, h2, _⟩
    refine ⟨(BelowMeas.labVal_true_iff _ _ bp).2 ⟨fun hb => ?_, not_lt.2 h1.le⟩,
      (hfalse _).2 h2⟩
    have h3 := ((wb_max_eq_bot_iff _ _).1 hb).1
    rw [show PriceSample.dA n b r hor l z = ⊥ from h3] at h1
    exact not_lt_bot h1
  · rintro ⟨h1, h2⟩
    have hne := boundary_ne hbp h1 h2
    have hz := fOf_ne_bot_of_lab_true h1
    have hz1 := fOf_ne_bot_of_lab_false h2
    have hle := not_lt.1 ((BelowMeas.labVal_true_iff _ _ bp).1 h1).2
    refine ⟨lt_of_le_of_ne hle fun heq => ?_, (hfalse _).1 h2, fun hu => hne ?_⟩
    · have hA : PriceSample.dA n b r hor l z ≠ ⊥ := fun hb => hz (by
        unfold fOf
        rw [heq, max_self, hb])
      obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.1 hA
      have hj : PriceSample.dJ n b r hor l z ≠ ⊥ := fun hb => hA (by
        rw [← heq, hb, WithBot.bot_add])
      obtain ⟨w, hw⟩ := WithBot.ne_bot_iff_exists.1 hj
      rw [← hv, ← hw, ← WithBot.coe_add, WithBot.coe_inj] at heq
      have hb : bp = v - w := by linarith
      exact hbp (hb ▸ sub_mem_ties hv.symm hw.symm)
    · obtain ⟨u, hu1⟩ := WithBot.ne_bot_iff_exists.1 hz
      obtain ⟨w, hw1⟩ := WithBot.ne_bot_iff_exists.1 hz1
      have e1 : PriceSample.uVal n b r hor l (t, z) bp = u := by
        change WithBot.unbotD 0 (fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l)
          bp z) = u
        rw [← hu1, WithBot.unbotD_coe]
      have e2 : PriceSample.wVal n b r hor l (t, z) bp = w := by
        change WithBot.unbotD 0 (fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l)
          bp (z + 1)) = w
        rw [← hw1, WithBot.unbotD_coe]
      rw [← hu1, ← hw1, ← e1, ← e2, hu]

/-- The sum over the box of the jumps at mark S is zero. -/
lemma jump_sum_S (hn : good n) (hr : r ≤ hor) (hl : ∀ k : Fin l.size, l.site k < l.j) :
    ∑ a ∈ bxG n hor l, jumpAt n b r hor l bp false a = 0 := by
  have h := S_sum_sub_eq_zero (H := PriceSample.hMax n b r) (S := bxG n hor l)
    (fun y hy => Finset.mem_union_left _ (fArr_support_bxG (b := b) (bp := bp) hn hr y hy))
    (shift_support_bxG hn hr) (labOrd_labAt hn hr hl bp)
  refine Eq.trans ?_ h
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => (sub_sub_sub_cancel_right _ _ _).symm

/-- The sum over the box of the jumps at mark E, as a sum over the columns. -/
lemma jump_sum_E (hn : good n) (hr : r ≤ hor) (hl : ∀ k : Fin l.size, l.site k < l.j)
    (hbp : bp ∉ tiePrices l) (t : ℝ) :
    0 ≤ ∑ a ∈ bxG n hor l, jumpAt n b r hor l bp true a ∧
    ENNReal.ofReal (∑ a ∈ bxG n hor l, jumpAt n b r hor l bp true a) =
      ∑' z : ℤ, if bp ∈ PriceSample.priceSet n b r hor l (t, z) then
        ENNReal.ofReal (PriceSample.priceInt n b r hor l (t, z) bp) else 0 := by
  have hSF : ∀ y, fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp y ≠ ⊥ →
      y ∈ bxG n hor l := fun y hy => Finset.mem_union_left _ (fArr_support_bxG hn hr y hy)
  have hO := labOrd_labAt (b := b) hn hr hl bp
  by_cases hz : ∃ z, labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp z =
      some true ∧ labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp (z + 1) =
        some false
  · obtain ⟨z, h1, h2⟩ := hz
    have h := E_sum_sub_eq_pint (H := PriceSample.hMax n b r) hSF (shift_support_bxG hn hr)
      ((gConeBox n hor l).finite_toSet.subset fun y hy => fArr_support_bxG hn hr y hy)
      hO h1 h2 (boundary_ne hbp h1 h2) (fun y => by
        rw [hMax_eq_sMax]
        exact sMax_ne_bot_of_good hn y)
    have hs : ∑ a ∈ bxG n hor l, jumpAt n b r hor l bp true a =
        PriceSample.priceInt n b r hor l (t, z) bp := by
      rw [← pintOf_eq_priceInt (o := (t, z)) (fOf_ne_bot_of_lab_true h1)
        (fOf_ne_bot_of_lab_false h2)]
      refine Eq.trans ?_ h
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => (sub_sub_sub_cancel_right _ _ _).symm
    refine ⟨?_, ?_⟩
    · rw [hs]
      exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    · rw [tsum_eq_single z, ite_eq_left ((mem_priceSet_iff hbp t z).2 ⟨h1, h2⟩), hs]
      intro z' hz'
      refine ite_eq_right fun hm => hz' ?_
      have h3 := (mem_priceSet_iff hbp t z').1 hm
      exact boundary_unique hO h1 h2 h3.1 h3.2
  · have h0 : ∑ a ∈ bxG n hor l, jumpAt n b r hor l bp true a = 0 :=
      E_sum_sub_eq_zero hSF (shift_support_bxG hn hr) hO fun z hz' => hz ⟨z, hz'⟩
    refine ⟨h0.ge, ?_⟩
    rw [h0, ENNReal.ofReal_zero]
    symm
    rw [tsum_eq_zero_iff]
    exact fun z => ite_eq_right fun hm => hz ⟨z, (mem_priceSet_iff hbp t z).1 hm⟩

lemma jump_tsum (hn : good n) (hr : r ≤ hor) (m : Bool) (f : ℝ → ℝ≥0∞) (hf : f 0 = 0) :
    ∑' a : ℤ, f (jumpAt n b r hor l bp m a) =
      ∑ a ∈ bxG n hor l, f (jumpAt n b r hor l bp m a) :=
  tsum_eq_sum fun a ha => by rw [JumpMean.jump_off l bp hn hr m ha, hf]

/-- The balance at mark E: positive jumps are negative jumps plus the price density. -/
theorem jump_balance_E (hn : good n) (hr : r ≤ hor) (hl : ∀ k : Fin l.size, l.site k < l.j)
    (hbp : bp ∉ tiePrices l) (t : ℝ) :
    ∑' a : ℤ, ENNReal.ofReal (jumpAt n b r hor l bp true a) =
      ∑' a : ℤ, ENNReal.ofReal (-jumpAt n b r hor l bp true a) +
        ∑' z : ℤ, if bp ∈ PriceSample.priceSet n b r hor l (t, z) then
          ENNReal.ofReal (PriceSample.priceInt n b r hor l (t, z) bp) else 0 := by
  obtain ⟨h0, h1⟩ := jump_sum_E (b := b) hn hr hl hbp t
  rw [jump_tsum hn hr true ENNReal.ofReal ENNReal.ofReal_zero,
    jump_tsum hn hr true (fun x => ENNReal.ofReal (-x)) (by simp), ← h1]
  exact sum_ofReal_split _ _ h0

/-- The balance at mark S: positive and negative jumps have the same sum. -/
theorem jump_balance_S (hn : good n) (hr : r ≤ hor) (hl : ∀ k : Fin l.size, l.site k < l.j) :
    ∑' a : ℤ, ENNReal.ofReal (jumpAt n b r hor l bp false a) =
      ∑' a : ℤ, ENNReal.ofReal (-jumpAt n b r hor l bp false a) := by
  have h0 := jump_sum_S (b := b) (bp := bp) hn hr hl
  rw [jump_tsum hn hr false ENNReal.ofReal ENNReal.ofReal_zero,
    jump_tsum hn hr false (fun x => ENNReal.ofReal (-x)) (by simp),
    sum_ofReal_split _ _ h0.ge, h0, ENNReal.ofReal_zero, add_zero]

end Point

end TetrominoDeposition.Exchange.PriceIdentity
