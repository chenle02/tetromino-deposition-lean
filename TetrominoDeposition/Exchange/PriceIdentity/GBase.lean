/-
Le Chen. Unlaunched shifted maximum gBot at clock cut r, shiftArr sSup
invariance, and endpoint properties on good clocks.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.PosAFromSel
public import TetrominoDeposition.Exchange.PriceTable.CappedLe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma passage_self_eq (n : Counts) (b : Marks) (s : Time) (x y : ℤ) :
    passage n b s s x y = if x = y then 0 else ⊥ := by
  have hwin : Ioc s s = (∅ : Set Time) := by ext t; simp
  have hw : weightsAt n b s s x y = (if x = y then {0} else ∅) := by
    ext q
    constructor
    · rintro ⟨cs, hcs⟩
      rw [hwin] at hcs
      have hpair : x = y ∧ q = 0 := by
        cases hcs with
        | stop none => exact ⟨rfl, rfl⟩
        | step hu => exact absurd hu (by simp)
      by_cases hxy : x = y
      · simp [hxy, hpair.2]
      · exact absurd hpair.1 hxy
    · intro hq
      by_cases hxy : x = y
      · subst hxy
        simp at hq
        subst hq
        refine ⟨[], ?_⟩
        rw [hwin]
        exact .stop (by intro u hu; simp at hu)
      · simp [hxy] at hq
  unfold passage
  rw [hw]
  by_cases hxy : x = y <;> simp [hxy]

lemma pval_self_eq {n : Counts} {b : Bits} (s : Time) (x y : ℤ) :
    PriceSample.pval n b s s x y = if x = y then (0 : WithBot ℝ) else ⊥ := by
  rw [WbMeas.pval_eq_wbmap, passage_self_eq]
  by_cases hxy : x = y <;> simp [hxy]

lemma hMax_zero {n : Counts} {b : Bits} (y : ℤ) :
    PriceSample.hMax n b 0 y = 0 := by
  have hIsG : IsGreatest (Set.range (fun x => PriceSample.pval n b 0 0 x y)) 0 := by
    constructor
    · exact ⟨y, by dsimp only; rw [pval_self_eq, ite_eq_left rfl]⟩
    · intro z hz
      obtain ⟨x, rfl⟩ := hz
      dsimp only
      rw [pval_self_eq]
      split_ifs <;> simp
  exact hIsG.csSup_eq

lemma hMax_eq_sMax (n : Counts) (b : Bits) (r : Time) (y : ℤ) :
    PriceSample.hMax n b r y = PriceSample.sMax n b r y := rfl

lemma F_le_shiftArr_le {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} (x : ℤ) :
    ∃ y : ℤ, F x ≤ PriceSample.shiftArr F lab y := by
  by_cases hlx : lab x = some true
  · refine ⟨x - 1, ?_⟩
    unfold PriceSample.shiftArr
    rw [sub_add_cancel, ite_eq_left hlx]
    exact le_max_right _ _
  · refine ⟨x, ?_⟩
    unfold PriceSample.shiftArr
    rw [ite_eq_right hlx]
    exact le_max_left _ _

lemma shiftArr_le_sSup_range {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool}
    (hF : BddAbove (Set.range F)) (y : ℤ) :
    PriceSample.shiftArr F lab y ≤ sSup (Set.range F) := by
  unfold PriceSample.shiftArr
  apply max_le
  · split_ifs
    · exact bot_le
    · exact le_csSup hF ⟨y, rfl⟩
  · split_ifs
    · exact le_csSup hF ⟨y + 1, rfl⟩
    · exact bot_le

lemma shiftArr_sSup_eq {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool}
    (hF : BddAbove (Set.range F)) :
    sSup (Set.range (fun y => PriceSample.shiftArr F lab y)) = sSup (Set.range F) := by
  have hB2 : BddAbove (Set.range (fun y => PriceSample.shiftArr F lab y)) := by
    obtain ⟨M, hM⟩ := hF
    exact ⟨M, by rintro z ⟨y, rfl⟩; dsimp only; exact le_trans (shiftArr_le_sSup_range (lab := lab) ⟨M, hM⟩ y) (csSup_le (Set.range_nonempty _) (by intro b hb; exact hM hb))⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨y, rfl⟩
    exact shiftArr_le_sSup_range (lab := lab) hF y
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := F_le_shiftArr_le (lab := lab) x
    exact le_trans hy (le_csSup hB2 ⟨y, rfl⟩)

/-- Unlaunched `WithBot ℝ` shifted maximum `G_b` at clock cut `r`. -/
def gBot (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) : WithBot ℝ :=
  sSup (Set.range (fun y : ℤ =>
    PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y + PriceSample.hMax n b r y))

lemma gBot_range_finite {n : Counts} {b : Bits} (hn : good n) (r hor : Time)
    (l : Ordered.Offers) (bp : ℝ) :
    (Set.range (fun y : ℤ =>
      PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
        (PriceSample.labAt n b r hor l bp) y + PriceSample.hMax n b r y)).Finite := by
  have hFfin := PriceTable.fArr_support_finite_all (b := b) hn r hor l bp
  let S : Set ℤ := {z : ℤ | PriceSample.fArr n b r hor l bp z ≠ ⊥}
  have hS : S.Finite := hFfin
  let D : Set ℤ := S ∪ (fun z => z - 1) '' S
  have hD : D.Finite := hS.union (hS.image (fun z => z - 1))
  let v : ℤ → WithBot ℝ := fun y =>
    PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y + PriceSample.hMax n b r y
  have hsub : Set.range v ⊆ insert ⊥ (v '' D) := by
    rintro z ⟨y, rfl⟩
    by_cases hyD : y ∈ D
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨y, hyD, rfl⟩)
    · have h1 : PriceSample.fArr n b r hor l bp y = ⊥ := by
        by_contra hne
        exact hyD (Or.inl (show y ∈ S from hne))
      have h2 : PriceSample.fArr n b r hor l bp (y + 1) = ⊥ := by
        by_contra hne
        exact hyD (Or.inr ⟨y + 1, hne, by simp⟩)
      have hsh : PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
          (PriceSample.labAt n b r hor l bp) y = ⊥ := by
        unfold PriceSample.shiftArr
        simp only [h1, h2]
        split_ifs <;> simp
      have hv : v y = ⊥ := by
        dsimp only [v]
        rw [hsh, WithBot.bot_add]
      rw [hv]
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
  exact ((hD.image v).insert ⊥).subset hsub

lemma gBot_isGreatest_of_good {n : Counts} {b : Bits} (hn : good n) {r hor : Time}
    (l : Ordered.Offers) (bp : ℝ) :
    IsGreatest (Set.range (fun y : ℤ =>
      PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
        (PriceSample.labAt n b r hor l bp) y + PriceSample.hMax n b r y))
      (gBot n b r hor l bp) := by
  have hfin := gBot_range_finite (b := b) hn r hor l bp
  have hne : (Set.range (fun y : ℤ =>
      PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
        (PriceSample.labAt n b r hor l bp) y + PriceSample.hMax n b r y)).Nonempty :=
    Set.range_nonempty _
  refine ⟨hne.csSup_mem hfin, ?_⟩
  intro z hz
  exact le_csSup hfin.bddAbove hz

lemma gBot_ne_bot_of_good {n : Counts} {b : Bits} (hn : good n) {r hor : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) (bp : ℝ) : gBot n b r hor l bp ≠ ⊥ := by
  have hdj : PriceSample.pval n b r hor l.j l.j ≠ ⊥ := by
    have h0 : (0 : WithBot ℤ) ≤ passage n (marks b) r hor l.j l.j := by
      obtain ⟨U, -, hU⟩ := Cell.passageComposition
      exact ((hU n hn (marks b)).2 r hor hrh l.j).2.1
    intro hp
    have hpass : passage n (marks b) r hor l.j l.j = ⊥ :=
      (WbMeas.pval_bot_iff _ _ _ _ _ _).mp hp
    rw [hpass] at h0
    simp at h0
  have hterm : PriceSample.dJ n b r hor l l.j + ((bp : ℝ) : WithBot ℝ) ≠ ⊥ :=
    fun h => (WbMeas.add_bot_iff _ _).mp h |>.elim hdj (fun h2 => WithBot.coe_ne_bot h2)
  have hF : PriceSample.fArr n b r hor l bp l.j ≠ ⊥ := by
    intro hf
    apply hterm
    exact ((WbMeas.max_bot_iff _ _).mp hf).2
  obtain ⟨y, hy⟩ := F_le_shiftArr_le (F := PriceSample.fArr n b r hor l bp)
    (lab := PriceSample.labAt n b r hor l bp) l.j
  have hsh_ne : PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y ≠ ⊥ := by
    intro hb
    rw [hb] at hy
    exact hF (le_bot_iff.mp hy)
  have hh_ne : PriceSample.hMax n b r y ≠ ⊥ := by
    rw [hMax_eq_sMax]
    exact sMax_ne_bot_of_good (hor := r) hn y
  have hv_ne : PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y + PriceSample.hMax n b r y ≠ ⊥ := by
    intro hv
    rcases (WbMeas.add_bot_iff _ _).mp hv with h | h
    · exact hsh_ne h
    · exact hh_ne h
  have hle : PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y + PriceSample.hMax n b r y ≤ gBot n b r hor l bp :=
    le_csSup (gBot_range_finite (b := b) hn r hor l bp).bddAbove (Set.mem_range_self y)
  intro hgb
  rw [hgb] at hle
  exact hv_ne (le_bot_iff.mp hle)

lemma gBot_ge_term_of_good {n : Counts} {b : Bits} (hn : good n) {r hor : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) (bp : ℝ) {y : ℤ} {v : ℝ}
    (h : (v : WithBot ℝ) ≤ PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y) :
    v + WithBot.unbotD 0 (PriceSample.hMax n b r y) ≤
      WithBot.unbotD 0 (gBot n b r hor l bp) := by
  have hh_ne : PriceSample.hMax n b r y ≠ ⊥ := by
    rw [hMax_eq_sMax]
    exact sMax_ne_bot_of_good (hor := r) hn y
  obtain ⟨H, hH⟩ := WithBot.ne_bot_iff_exists.mp hh_ne
  obtain ⟨G, hG⟩ := WithBot.ne_bot_iff_exists.mp (gBot_ne_bot_of_good hn hrh l bp)
  have hle_s : PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y + PriceSample.hMax n b r y ≤ gBot n b r hor l bp :=
    le_csSup (gBot_range_finite (b := b) hn r hor l bp).bddAbove (Set.mem_range_self y)
  have h1 : ((v : WithBot ℝ) + PriceSample.hMax n b r y) ≤ gBot n b r hor l bp :=
    le_trans (add_le_add h le_rfl) hle_s
  rw [← hH, ← hG, ← WithBot.coe_add] at h1
  have hreal : v + H ≤ G := WithBot.coe_le_coe.mp h1
  rw [← hH, ← hG]
  exact hreal

end TetrominoDeposition.Exchange.PriceIdentity
