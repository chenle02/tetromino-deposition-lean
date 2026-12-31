/-
Le Chen. Unshifted cut maximum identities for PriceSample dA, dJ and fArr
with hMax, and gBot at clock cut 0.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.GBase

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma wb_max_add (a b c : WithBot ℝ) : max a b + c = max (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add h le_rfl)]
  · rw [max_eq_left h, max_eq_left (add_le_add h le_rfl)]

lemma wb_min_add (a b c : WithBot ℝ) : min a b + c = min (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add h le_rfl)]
  · rw [min_eq_right h, min_eq_right (add_le_add h le_rfl)]

lemma wbSup_add {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → WithBot ℝ) (c : WithBot ℝ) :
    s.sup f + c = s.sup (fun i => f i + c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s hi ih =>
    by_cases hse : s.Nonempty
    · simp only [Finset.sup_insert]
      rw [wb_max_add, ih hse]
    · have hse' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
      subst hse'
      simp

lemma range_finite_of_support_finite {f : ℤ → WithBot ℝ}
    (hS : {z : ℤ | f z ≠ ⊥}.Finite) : (Set.range f).Finite := by
  have hsub : Set.range f ⊆ insert ⊥ (f '' {z : ℤ | f z ≠ ⊥}) := by
    rintro z ⟨x, rfl⟩
    by_cases hx : f x = ⊥
    · rw [hx]
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨x, hx, rfl⟩)
  exact ((hS.image f).insert ⊥).subset hsub

lemma univ_fin_size_nonempty (l : Ordered.Offers) :
    (Finset.univ : Finset (Fin l.size)).Nonempty :=
  ⟨(⟨0, l.nonempty⟩ : Fin l.size), Finset.mem_univ _⟩

lemma dA_add_hMax_le {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) (w : ℤ) :
    PriceSample.dA n b r hor l w + PriceSample.hMax n b r w ≤
      PriceSample.mABot n b hor l := by
  unfold PriceSample.dA
  rw [wbSup_add _ (univ_fin_size_nonempty l)]
  apply Finset.sup_le
  intro k _
  have hcut : PriceSample.sMax n b r w + PriceSample.pval n b r hor w (l.site k) ≤
      PriceSample.sMax n b hor (l.site k) :=
    (maxCut_isGreatest (b := b) hn hrh (l.site k)).2 (Set.mem_range_self w)
  have hmaxle : PriceSample.hMax n b r w + PriceSample.pval n b r hor w (l.site k) ≤
      PriceSample.sMax n b hor (l.site k) := by
    rw [hMax_eq_sMax n b r w]
    exact hcut
  calc
    ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b r hor w (l.site k) +
        PriceSample.hMax n b r w =
        ((l.offer k : ℝ) : WithBot ℝ) +
          (PriceSample.hMax n b r w + PriceSample.pval n b r hor w (l.site k)) := by ac_rfl
    _ ≤ ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k) :=
        add_le_add le_rfl hmaxle
    _ ≤ PriceSample.mABot n b hor l := offer_sMax_le_mABot (b := b) (hor := hor) l k

lemma dJ_add_hMax_le {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) (w : ℤ) :
    PriceSample.dJ n b r hor l w + PriceSample.hMax n b r w ≤
      PriceSample.mJBot n b hor l := by
  have hcut : PriceSample.sMax n b r w + PriceSample.pval n b r hor w l.j ≤
      PriceSample.sMax n b hor l.j :=
    (maxCut_isGreatest (b := b) hn hrh l.j).2 (Set.mem_range_self w)
  show PriceSample.pval n b r hor w l.j + PriceSample.hMax n b r w ≤
    PriceSample.mJBot n b hor l
  rw [hMax_eq_sMax n b r w, add_comm]
  exact hcut

lemma exists_dA_add_hMax_eq_mABot {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) :
    ∃ w : ℤ, PriceSample.dA n b r hor l w + PriceSample.hMax n b r w =
      PriceSample.mABot n b hor l := by
  obtain ⟨k₀, hk₀⟩ := maxIdx_nonempty (b := b) hn (hor := hor) l
  have hk_eq : ((l.offer k₀ : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k₀) =
      PriceSample.mABot n b hor l := maxIdx_mem_iff.mp hk₀
  obtain ⟨w₀, hw₀⟩ := (maxCut_isGreatest (b := b) hn hrh (l.site k₀)).1
  dsimp only at hw₀
  have hw0_le := dA_add_hMax_le (b := b) hn hrh l w₀
  have hw0_ge : PriceSample.mABot n b hor l ≤
      PriceSample.dA n b r hor l w₀ + PriceSample.hMax n b r w₀ := by
    have hsup : ((l.offer k₀ : ℝ) : WithBot ℝ) +
        PriceSample.pval n b r hor w₀ (l.site k₀) ≤ PriceSample.dA n b r hor l w₀ := by
      unfold PriceSample.dA
      exact Finset.le_sup (f := fun k : Fin l.size =>
        ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b r hor w₀ (l.site k))
        (Finset.mem_univ k₀)
    have h1 := add_le_add hsup (le_refl (PriceSample.hMax n b r w₀))
    have heq : ((l.offer k₀ : ℝ) : WithBot ℝ) +
        PriceSample.pval n b r hor w₀ (l.site k₀) + PriceSample.hMax n b r w₀ =
        ((l.offer k₀ : ℝ) : WithBot ℝ) +
          (PriceSample.hMax n b r w₀ + PriceSample.pval n b r hor w₀ (l.site k₀)) := by ac_rfl
    have hhp : PriceSample.hMax n b r w₀ + PriceSample.pval n b r hor w₀ (l.site k₀) =
        PriceSample.sMax n b hor (l.site k₀) := by
      rw [hMax_eq_sMax n b r w₀]
      exact hw₀
    have hL : ((l.offer k₀ : ℝ) : WithBot ℝ) +
        PriceSample.pval n b r hor w₀ (l.site k₀) + PriceSample.hMax n b r w₀ =
        PriceSample.mABot n b hor l := by
      rw [heq, hhp, hk_eq]
    exact le_trans (le_of_eq hL.symm) h1
  exact ⟨w₀, le_antisymm hw0_le hw0_ge⟩

lemma exists_dJ_add_hMax_eq_mJBot {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) :
    ∃ w : ℤ, PriceSample.dJ n b r hor l w + PriceSample.hMax n b r w =
      PriceSample.mJBot n b hor l := by
  obtain ⟨w₀, hw₀⟩ := (maxCut_isGreatest (b := b) hn hrh l.j).1
  dsimp only at hw₀
  refine ⟨w₀, ?_⟩
  show PriceSample.pval n b r hor w₀ l.j + PriceSample.hMax n b r w₀ =
    PriceSample.sMax n b hor l.j
  rw [hMax_eq_sMax n b r w₀, add_comm]
  exact hw₀

lemma dA_hMax_sSup {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) :
    sSup (Set.range (fun w => PriceSample.dA n b r hor l w + PriceSample.hMax n b r w)) =
      PriceSample.mABot n b hor l := by
  have hB : BddAbove (Set.range (fun w =>
      PriceSample.dA n b r hor l w + PriceSample.hMax n b r w)) :=
    ⟨PriceSample.mABot n b hor l, by
      rintro z ⟨w, rfl⟩
      exact dA_add_hMax_le (b := b) hn hrh l w⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨w, rfl⟩
    exact dA_add_hMax_le (b := b) hn hrh l w
  · obtain ⟨w₀, hw0⟩ := exists_dA_add_hMax_eq_mABot (b := b) hn hrh l
    have hmem : PriceSample.dA n b r hor l w₀ + PriceSample.hMax n b r w₀ ∈
        Set.range (fun w => PriceSample.dA n b r hor l w + PriceSample.hMax n b r w) :=
      Set.mem_range_self w₀
    rw [hw0] at hmem
    exact le_csSup hB hmem

lemma dJ_hMax_sSup {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) :
    sSup (Set.range (fun w => PriceSample.dJ n b r hor l w + PriceSample.hMax n b r w)) =
      PriceSample.mJBot n b hor l := by
  simpa only [PriceSample.dJ, PriceSample.hMax, PriceSample.mJBot, PriceSample.sMax, add_comm] using
    (maxCut_isGreatest (b := b) hn hrh l.j).csSup_eq

lemma fArr_hMax_sSup {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) (bp : ℝ) :
    sSup (Set.range (fun y => PriceSample.fArr n b r hor l bp y + PriceSample.hMax n b r y)) =
      max (PriceSample.mABot n b hor l) (PriceSample.mJBot n b hor l + (bp : WithBot ℝ)) := by
  have hpoint (y : ℤ) :
      PriceSample.fArr n b r hor l bp y + PriceSample.hMax n b r y ≤
        max (PriceSample.mABot n b hor l) (PriceSample.mJBot n b hor l + (bp : WithBot ℝ)) := by
    unfold PriceSample.fArr
    rw [wb_max_add]
    apply max_le
    · exact le_trans (dA_add_hMax_le (b := b) hn hrh l y) (le_max_left _ _)
    · have hdJy := dJ_add_hMax_le (b := b) hn hrh l y
      have hcomm : PriceSample.dJ n b r hor l y + (bp : WithBot ℝ) +
          PriceSample.hMax n b r y =
          (PriceSample.dJ n b r hor l y + PriceSample.hMax n b r y) + (bp : WithBot ℝ) := by ac_rfl
      rw [hcomm]
      exact le_trans (add_le_add hdJy le_rfl) (le_max_right _ _)
  have hB : BddAbove (Set.range (fun y =>
      PriceSample.fArr n b r hor l bp y + PriceSample.hMax n b r y)) :=
    ⟨_, by rintro z ⟨y, rfl⟩; exact hpoint y⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨y, rfl⟩
    exact hpoint y
  · apply max_le
    · obtain ⟨w_A, hw_A⟩ := exists_dA_add_hMax_eq_mABot (b := b) hn hrh l
      have hle1 : PriceSample.dA n b r hor l w_A ≤ PriceSample.fArr n b r hor l bp w_A := by
        unfold PriceSample.fArr
        exact le_max_left _ _
      have h1 := add_le_add hle1 (le_refl (PriceSample.hMax n b r w_A))
      rw [hw_A] at h1
      exact le_trans h1 (le_csSup hB (Set.mem_range_self w_A))
    · obtain ⟨w_J, hw_J⟩ := exists_dJ_add_hMax_eq_mJBot (b := b) hn hrh l
      have hle1 : PriceSample.dJ n b r hor l w_J + (bp : WithBot ℝ) ≤
          PriceSample.fArr n b r hor l bp w_J := by
        unfold PriceSample.fArr
        exact le_max_right _ _
      have h1 := add_le_add hle1 (le_refl (PriceSample.hMax n b r w_J))
      have hLHS : PriceSample.dJ n b r hor l w_J + (bp : WithBot ℝ) +
          PriceSample.hMax n b r w_J =
          PriceSample.mJBot n b hor l + (bp : WithBot ℝ) := by
        have e : PriceSample.dJ n b r hor l w_J + (bp : WithBot ℝ) +
            PriceSample.hMax n b r w_J =
            (PriceSample.dJ n b r hor l w_J + PriceSample.hMax n b r w_J) +
              (bp : WithBot ℝ) := by ac_rfl
        rw [e, hw_J]
      rw [hLHS] at h1
      exact le_trans h1 (le_csSup hB (Set.mem_range_self w_J))

lemma fArr_range_finite {n : Counts} {b : Bits} (hn : good n) (r hor : Time)
    (l : Ordered.Offers) (bp : ℝ) :
    (Set.range (PriceSample.fArr n b r hor l bp)).Finite :=
  range_finite_of_support_finite (PriceTable.fArr_support_finite_all (b := b) hn r hor l bp)

lemma gBot_zero {n : Counts} {b : Bits} (hn : good n) (hor : Time)
    (l : Ordered.Offers) (bp : ℝ) :
    gBot n b 0 hor l bp =
      max (PriceSample.mABot n b hor l) (PriceSample.mJBot n b hor l + (bp : WithBot ℝ)) := by
  have hFfin := fArr_range_finite (b := b) hn 0 hor l bp
  have h1 : (Set.range (fun y =>
      PriceSample.shiftArr (PriceSample.fArr n b 0 hor l bp)
        (PriceSample.labAt n b 0 hor l bp) y + PriceSample.hMax n b 0 y)) =
      Set.range (fun y => PriceSample.shiftArr (PriceSample.fArr n b 0 hor l bp)
        (PriceSample.labAt n b 0 hor l bp) y) := by
    congr 1
    funext y
    rw [hMax_zero, add_zero]
  unfold gBot
  rw [h1, shiftArr_sSup_eq hFfin.bddAbove]
  have h2 := fArr_hMax_sSup (b := b) hn (r := (0 : Time)) (bot_le : (0 : Time) ≤ hor) l bp
  rw [show (Set.range (fun y => PriceSample.fArr n b 0 hor l bp y +
      PriceSample.hMax n b 0 y)) = Set.range (PriceSample.fArr n b 0 hor l bp) from by
    congr 1
    funext y
    rw [hMax_zero, add_zero]] at h2
  exact h2

end TetrominoDeposition.Exchange.PriceIdentity
