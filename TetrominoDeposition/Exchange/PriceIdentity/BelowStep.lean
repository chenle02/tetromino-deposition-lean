/-
Le Chen. Just below a ring u of mark m on good, exactDepth clocks, the shifted maximum gBot at
cut s equals gvBot computed from cut-u arrivals and open continuation hMaxB, for prices bp
outside a finite tie set.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.RingStep
public import TetrominoDeposition.Exchange.PriceIdentity.GBotConst

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

def gvLab (m : Bool) (a : ℤ) (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) :
    ℤ → Option Bool :=
  if m then PriceSample.launchLab a F lab else lab

lemma gvBot_eq (m : Bool) (a : ℤ) (F H0 : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) :
    gvBot m a F H0 lab =
      gSup (PriceSample.shiftArr (jUp m a F) (gvLab m a F lab)) H0 := by
  cases m <;> rfl

lemma gSup_eq_of_finset (Xbox : Finset ℤ) {F1 F2 H1 H2 : ℤ → WithBot ℝ}
    (hfin1 : (Set.range (fun y => F1 y + H1 y)).Finite)
    (hfin2 : (Set.range (fun y => F2 y + H2 y)).Finite)
    (hout1 : ∀ y, y ∉ Xbox → F1 y = ⊥)
    (hout2 : ∀ y, y ∉ Xbox → F2 y = ⊥)
    (hin : ∀ y, y ∈ Xbox → F1 y = F2 y)
    (hHin : ∀ y, y ∈ Xbox → H1 y = H2 y) :
    gSup F1 H1 = gSup F2 H2 := by
  unfold gSup
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨y, rfl⟩
    simp only
    by_cases hy : y ∈ Xbox
    · rw [hin y hy, hHin y hy]
      exact le_csSup hfin2.bddAbove (Set.mem_range_self y)
    · rw [hout1 y hy, WithBot.bot_add]
      exact bot_le
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨y, rfl⟩
    simp only
    by_cases hy : y ∈ Xbox
    · rw [← hin y hy, ← hHin y hy]
      exact le_csSup hfin1.bddAbove (Set.mem_range_self y)
    · rw [hout2 y hy, WithBot.bot_add]
      exact bot_le

lemma shiftArr_support_finite {F : ℤ → WithBot ℝ}
    (hF : {z : ℤ | F z ≠ ⊥}.Finite) (lab : ℤ → Option Bool) :
    {z : ℤ | PriceSample.shiftArr F lab z ≠ ⊥}.Finite := by
  apply (hF.union (hF.image (fun z => z - 1))).subset
  exact shiftArr_support_subset (S := {z : ℤ | F z ≠ ⊥}) (fun z hz => hz)

lemma shiftArr_congr_at {F1 F2 : ℤ → WithBot ℝ} {l1 l2 : ℤ → Option Bool} {x : ℤ}
    (hf : F1 x = F2 x) (hf1 : F1 (x + 1) = F2 (x + 1))
    (hl : l1 x = l2 x) (hl1 : l1 (x + 1) = l2 (x + 1)) :
    PriceSample.shiftArr F1 l1 x = PriceSample.shiftArr F2 l2 x := by
  unfold PriceSample.shiftArr
  rw [hf, hf1, hl, hl1]

lemma jUp_max_add (m : Bool) (a : ℤ) (dA dJ : ℤ → WithBot ℝ) (bp : ℝ) (y : ℤ) :
    jUp m a (fun z => max (dA z) (dJ z + (bp : WithBot ℝ))) y =
      max (jUp m a dA y) (jUp m a dJ y + (bp : WithBot ℝ)) := by
  rw [jUp_max, jUp_add_right]

def tieSetU (dA dJ : ℤ → WithBot ℝ) (a : ℤ) (L : Finset ℤ) : Set ℝ :=
  ⋃ y ∈ (L : Set ℤ), tieSet4 (dA y) (dJ y) (dA a) (dJ a)

lemma tieSetU_finite (dA dJ : ℤ → WithBot ℝ) (a : ℤ) (L : Finset ℤ) :
    (tieSetU dA dJ a L).Finite := by
  apply Set.Finite.biUnion L.finite_toSet
  intro y _
  exact tieSet4_finite _ _ _ _

lemma noTie4_of_not_mem_tieSetU {dA dJ : ℤ → WithBot ℝ} {a : ℤ} {L : Finset ℤ}
    {bp : ℝ} (hbp : bp ∉ tieSetU dA dJ a L) {y : ℤ} (hy : y ∈ L) :
    NoTie4 (dA y) (dJ y) (dA a) (dJ a) bp := by
  apply noTie4_of_not_mem
  intro hmem
  apply hbp
  exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, hmem⟩⟩

def belowS (n : Counts) (hor : Time) (l : Ordered.Offers) (a : ℤ) : Finset ℤ :=
  gConeBox n hor l ∪ ({a - 1, a, a + 1} : Finset ℤ)

def belowX (n : Counts) (hor : Time) (l : Ordered.Offers) (a : ℤ) : Finset ℤ :=
  belowS n hor l a ∪ (belowS n hor l a).image (fun z => z - 1)

def belowBox (n : Counts) (hor : Time) (l : Ordered.Offers) (a : ℤ) : Finset ℤ :=
  belowX n hor l a ∪ (belowX n hor l a).image (fun z => z + 1)

section BoxMem

variable {n : Counts} {hor : Time} {l : Ordered.Offers} {a x : ℤ}

lemma a_mem_belowX : a ∈ belowX n hor l a := by
  unfold belowX belowS
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  simp

lemma mem_belowL_of_mem_belowX (hx : x ∈ belowX n hor l a) :
    x ∈ belowBox n hor l a := by
  unfold belowBox
  exact Finset.mem_union_left _ hx

lemma succ_mem_belowL_of_mem_belowX (hx : x ∈ belowX n hor l a) :
    x + 1 ∈ belowBox n hor l a := by
  unfold belowBox
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma mem_belowS_of_not_mem_belowX (hx : x ∉ belowX n hor l a) : x ∉ belowS n hor l a :=
  fun h => hx (by
    unfold belowX
    exact Finset.mem_union_left _ h)

lemma succ_not_mem_belowS_of_not_mem_belowX (hx : x ∉ belowX n hor l a) :
    x + 1 ∉ belowS n hor l a := by
  intro h
  apply hx
  unfold belowX
  apply Finset.mem_union_right
  rw [Finset.mem_image]
  exact ⟨x + 1, h, by ring⟩

lemma gCone_not_mem_of_not_mem_belowS (hx : x ∉ belowS n hor l a) :
    x ∉ gConeBox n hor l := fun h => hx (by
  unfold belowS
  exact Finset.mem_union_left _ h)

lemma winBox_not_mem_of_not_mem_belowS (hx : x ∉ belowS n hor l a) :
    x ∉ winBoxAll n hor l := fun h => hx (by
  apply Finset.mem_union_left
  exact winBoxAll_subset_gConeBox n hor l h)

end BoxMem

lemma fArr_eq_bot_of_not_mem_gConeBox' {n : Counts} {b : Bits} (hn : good n)
    {u hor : Time} (hrh : u ≤ hor) (l : Ordered.Offers) (bp : ℝ) {z : ℤ}
    (hz : z ∉ gConeBox n hor l) :
    PriceSample.fArr n b u hor l bp z = ⊥ := by
  apply PriceTable.fArr_bot_of_not_mem_reach hn l bp
  intro hreach
  have hw : z ∈ winBoxAll n hor l :=
    Finset.mem_coe.mp (reachFinSet_subset_winBoxAll hn b hrh l hreach)
  exact hz (winBoxAll_subset_gConeBox n hor l hw)

lemma jUp_eq_bot_of_not_mem_belowS {n : Counts} {b : Bits} (hn : good n)
    {u hor : Time} (hrh : u ≤ hor) {l : Ordered.Offers} {a z : ℤ} {m : Bool} {bp : ℝ}
    (hz : z ∉ belowS n hor l a) :
    jUp m a (PriceSample.fArr n b u hor l bp) z = ⊥ := by
  have hzG := gCone_not_mem_of_not_mem_belowS hz
  have hfz : PriceSample.fArr n b u hor l bp z = ⊥ :=
    fArr_eq_bot_of_not_mem_gConeBox' hn hrh l bp hzG
  have hzA : z ≠ a := by
    intro hza
    apply hz
    subst hza
    unfold belowS
    apply Finset.mem_union_right
    simp
  cases m with
  | true =>
    have hsub : ({a - 1, a, a + 1} : Finset ℤ) ⊆ belowS n hor l a := by
      unfold belowS; exact Finset.subset_union_right
    have hna : z ≠ a := hzA
    have hn1 : z ≠ a - 1 := by
      intro h; apply hz; apply hsub; simp [h]
    have hn3 : z ≠ a + 1 := by
      intro h; apply hz; apply hsub; simp [h]
    rw [jUp_true, launchArr_far hna hn1 hn3]
    exact hfz
  | false =>
    rw [jUp_false, stayUp_ne hzA]
    exact hfz

lemma exists_below_gBot_eq_gvBot {n : Counts} {b : Bits} (hn : good n) (hex : exactDepth n)
    {u hor : Time} (hu0 : (0 : Time) < u) (huh : u ≤ hor)
    {a : ℤ} {m : Bool} (hra : ring n a u) (hmark : b (a, leftLim (n a) u) = m)
    (l : Ordered.Offers) (bp : ℝ)
    (hbp : bp ∉ tieSetU (PriceSample.dA n b u hor l) (PriceSample.dJ n b u hor l) a
      (belowBox n hor l a)) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u,
      gBot n b s hor l bp =
        gvBot m a (PriceSample.fArr n b u hor l bp) (PassBefore.hMaxB n b u)
          (PriceSample.labAt n b u hor l bp) := by
  classical
  let L := belowBox n hor l a
  have hLne : L.Nonempty := ⟨a, mem_belowL_of_mem_belowX a_mem_belowX⟩
  obtain ⟨s_lo1, hs_lo1, hdJbody⟩ :=
    exists_dA_dJ_below_jUp hn hex hu0 huh hra hmark l L hLne
  obtain ⟨s₀, hs₀u, havoid⟩ := exists_low_avoiding_finset hn.1 hu0 L
  refine ⟨max s_lo1 s₀, max_lt hs_lo1 hs₀u, ?_⟩
  intro s hs
  have hs1 : s ∈ Ioo s_lo1 u :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2⟩
  have hs0 : s ∈ Ioo s₀ u :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, hs.2⟩
  have hs_hor : s ≤ hor := le_trans (le_of_lt hs.2) huh
  have hf_arr : ∀ z ∈ L, PriceSample.fArr n b s hor l bp z =
      jUp m a (PriceSample.fArr n b u hor l bp) z := by
    intro z hzL
    obtain ⟨hdA, hdJ⟩ := hdJbody s hs1 z hzL
    unfold PriceSample.fArr
    rw [hdA, hdJ]
    exact (jUp_max_add m a (PriceSample.dA n b u hor l) (PriceSample.dJ n b u hor l) bp z).symm
  have hlab_all : ∀ z ∈ L, PriceSample.labAt n b s hor l bp z =
      gvLab m a (PriceSample.fArr n b u hor l bp)
        (PriceSample.labAt n b u hor l bp) z := by
    intro z hzL
    obtain ⟨hdA, hdJ⟩ := hdJbody s hs1 z hzL
    cases m with
    | false =>
      rw [labAt_eq_labVal, hdA, hdJ]
      simp only [jUp_false]
      rw [labVal_stayUp_pair]
      exact (labAt_eq_labVal n b u hor l bp z).symm
    | true =>
      rw [labAt_eq_labVal, hdA, hdJ]
      simp only [jUp_true]
      have hnt := noTie4_of_not_mem_tieSetU hbp hzL
      have hlaunch := launchLabel_eq_of_noTie4
        (PriceSample.dA n b u hor l) (PriceSample.dJ n b u hor l) a z bp hnt
      have hFfun : (fun w => max (PriceSample.dA n b u hor l w)
          (PriceSample.dJ n b u hor l w + (bp : WithBot ℝ))) =
          PriceSample.fArr n b u hor l bp := rfl
      have hLfun : (fun w => labVal (PriceSample.dA n b u hor l w)
          (PriceSample.dJ n b u hor l w) bp) =
          PriceSample.labAt n b u hor l bp := by
        funext w; exact (labAt_eq_labVal n b u hor l bp w).symm
      rw [hFfun, hLfun] at hlaunch
      exact hlaunch
  have hH_all : ∀ z ∈ L, PriceSample.hMax n b s z = PassBefore.hMaxB n b u z := by
    intro z hzL
    apply Eq.symm
    apply PassBefore.hMaxB_eq_hMax_of_quiet hn hs.2 z
    intro v hv0 hvu
    exact havoid v (lt_trans hs0.1 hv0) hvu z hzL
  have hF1fin : (Set.range (fun y =>
      PriceSample.shiftArr (PriceSample.fArr n b s hor l bp)
        (PriceSample.labAt n b s hor l bp) y + PriceSample.hMax n b s y)).Finite :=
    gBot_range_finite hn s hor l bp
  have hF2fin : (Set.range (fun y =>
      PriceSample.shiftArr (jUp m a (PriceSample.fArr n b u hor l bp))
        (gvLab m a (PriceSample.fArr n b u hor l bp)
          (PriceSample.labAt n b u hor l bp)) y + PassBefore.hMaxB n b u y)).Finite := by
    apply range_add_left_finite
    apply shiftArr_support_finite
    apply jUp_support_finite
    exact PriceTable.fArr_support_finite_all (b := b) hn u hor l bp
  have hgb : gBot n b s hor l bp = gSup (PriceSample.shiftArr
      (PriceSample.fArr n b s hor l bp) (PriceSample.labAt n b s hor l bp))
      (PriceSample.hMax n b s) := rfl
  rw [hgb, gvBot_eq]
  apply gSup_eq_of_finset (belowX n hor l a) hF1fin hF2fin
  · intro y hy
    have hyS : y ∉ belowS n hor l a := mem_belowS_of_not_mem_belowX hy
    have hyG := gCone_not_mem_of_not_mem_belowS hyS
    exact pArr_eq_bot_of_not_mem_gConeBox (b := b) (l := l) (bp := bp) hn hs_hor hyG
  · intro y hy
    have hyS : y ∉ belowS n hor l a := mem_belowS_of_not_mem_belowX hy
    have hy1S : y + 1 ∉ belowS n hor l a :=
      succ_not_mem_belowS_of_not_mem_belowX hy
    have hb1 : jUp m a (PriceSample.fArr n b u hor l bp) y = ⊥ :=
      jUp_eq_bot_of_not_mem_belowS hn huh hyS
    have hb2 : jUp m a (PriceSample.fArr n b u hor l bp) (y + 1) = ⊥ :=
      jUp_eq_bot_of_not_mem_belowS hn huh hy1S
    exact shiftArr_fArr_eq_bot_of_not_mem hb1 hb2
  · intro y hy
    have hxL := mem_belowL_of_mem_belowX hy
    have hx1L := succ_mem_belowL_of_mem_belowX hy
    exact shiftArr_congr_at (hf_arr y hxL) (hf_arr (y + 1) hx1L)
      (hlab_all y hxL) (hlab_all (y + 1) hx1L)
  · intro y hy
    exact hH_all y (mem_belowL_of_mem_belowX hy)

end TetrominoDeposition.Exchange.PriceIdentity
