/-
Le Chen. Constancy of dA, dJ, fArr, labAt and the unlaunched shifted maximum gBot on cut-time
intervals avoiding cone ring times.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.KBot
public import TetrominoDeposition.Exchange.PriceIdentity.PosCutConst

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable Speed.AffineTails

lemma reachFinSet_subset_winBoxAll {n : Counts} (hn : good n) (b : Bits) {r hor : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) :
    reachFinSet n b r hor l ⊆ (winBoxAll n hor l : Set ℤ) := by
  intro w hw
  unfold reachFinSet at hw
  rcases hw with hA | hJ
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hA
    have hp : passage n (marks b) r hor w (l.site k) ≠ ⊥ := hk
    have hd := abs_sub_le_of_passage_ne_bot hn hrh hp
    rw [abs_le] at hd
    apply Finset.mem_union.mpr
    left
    unfold winBoxA
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ k, ?_⟩
    rw [Finset.mem_Icc]
    constructor <;> omega
  · have hp : passage n (marks b) r hor w l.j ≠ ⊥ := hJ
    have hd := abs_sub_le_of_passage_ne_bot hn hrh hp
    rw [abs_le] at hd
    apply Finset.mem_union.mpr
    right
    unfold winBoxJ
    rw [Finset.mem_Icc]
    constructor <;> omega

/-- The finite box containing all `PArr` support sites at any cut `r ≤ hor`
and price `bp`. -/
def gConeBox (n : Counts) (hor : Time) (l : Ordered.Offers) : Finset ℤ :=
  winBoxAll n hor l ∪ (winBoxAll n hor l).image (fun z => z - 1)

lemma winBoxAll_subset_gConeBox (n : Counts) (hor : Time) (l : Ordered.Offers) :
    winBoxAll n hor l ⊆ gConeBox n hor l := Finset.subset_union_left

lemma pval_rightWindow_eq_between {n : Counts} (hn : good n) {b : Bits} {hor s₁ s₂ : Time}
    (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (J : Finset ℤ)
    (hno : ∀ r ∈ ringTimesSet n hor J, ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ)))
    (x y : ℤ) (hyJ : y ∈ J) :
    PriceSample.pval n b s₁ hor x y = PriceSample.pval n b s₂ hor x y := by
  unfold PriceSample.pval
  rw [passage_rightWindow_eq_between hn hs12 hs2 J hno x y hyJ]

lemma pval_leftWindow_eq_between {n : Counts} (hn : good n) {b : Bits} {hor s₁ s₂ : Time}
    (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (J : Finset ℤ)
    (hno : ∀ r ∈ ringTimesSet n hor J, ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ)))
    (x y : ℤ) (hyJ : y ∈ J) :
    PriceSample.pval n b 0 s₁ x y = PriceSample.pval n b 0 s₂ x y := by
  unfold PriceSample.pval
  rw [passage_leftWindow_eq_between hn hs12 hs2 J hno x y hyJ]

lemma fArr_eq_of_pval_eq {n : Counts} {b : Bits} {r₁ r₂ hor : Time} {l : Ordered.Offers}
    {bp : ℝ} (hdA : ∀ y, PriceSample.dA n b r₁ hor l y = PriceSample.dA n b r₂ hor l y)
    (hdJ : ∀ y, PriceSample.dJ n b r₁ hor l y = PriceSample.dJ n b r₂ hor l y) :
    PriceSample.fArr n b r₁ hor l bp = PriceSample.fArr n b r₂ hor l bp := by
  funext y
  unfold PriceSample.fArr
  rw [hdA y, hdJ y]

lemma labAt_eq_of_fArr_eq {n : Counts} {b : Bits} {r₁ r₂ hor : Time} {l : Ordered.Offers}
    {bp : ℝ}
    (hF : PriceSample.fArr n b r₁ hor l bp = PriceSample.fArr n b r₂ hor l bp)
    (hdA : ∀ y, PriceSample.dA n b r₁ hor l y = PriceSample.dA n b r₂ hor l y)
    (hdJ : ∀ y, PriceSample.dJ n b r₁ hor l y = PriceSample.dJ n b r₂ hor l y) :
    PriceSample.labAt n b r₁ hor l bp = PriceSample.labAt n b r₂ hor l bp := by
  funext y
  unfold PriceSample.labAt
  rw [hF, hdA y, hdJ y]

lemma shiftArr_eq_of_fArr_lab_eq {F G : ℤ → WithBot ℝ} {lf lg : ℤ → Option Bool}
    (hF : F = G) (hl : lf = lg) :
    PriceSample.shiftArr F lf = PriceSample.shiftArr G lg := by
  rw [hF, hl]

section Constancy

variable {n : Counts} {b : Bits} {hor r₁ r₂ s : Time} {l : Ordered.Offers} {bp : ℝ}

lemma dA_eq_between (hn : good n) (hs1 : r₁ ≤ s) (hs2 : s ≤ r₂) (hs2h : r₂ ≤ hor)
    (hnoW : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (r₂ : ℝ))) (y : ℤ) :
    PriceSample.dA n b s hor l y = PriceSample.dA n b r₁ hor l y := by
  have hs2r : (s : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hs2
  have hno1 : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (s : ℝ)) := by
    intro r hr ⟨h1, h2⟩
    exact hnoW r hr ⟨h1, le_trans h2 hs2r⟩
  unfold PriceSample.dA
  apply Finset.sup_congr rfl
  intro k _
  rw [pval_rightWindow_eq_between hn hs1 (le_trans hs2 hs2h) _ hno1 y (l.site k)
    (site_mem_winBoxAll n hor l k)]

lemma dJ_eq_between (hn : good n) (hs1 : r₁ ≤ s) (hs2 : s ≤ r₂) (hs2h : r₂ ≤ hor)
    (hnoW : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (r₂ : ℝ))) (y : ℤ) :
    PriceSample.dJ n b s hor l y = PriceSample.dJ n b r₁ hor l y := by
  have hs2r : (s : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hs2
  have hno1 : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (s : ℝ)) := by
    intro r hr ⟨h1, h2⟩
    exact hnoW r hr ⟨h1, le_trans h2 hs2r⟩
  exact (pval_rightWindow_eq_between (b := b) hn hs1 (le_trans hs2 hs2h) _ hno1 y l.j
    (jSite_mem_winBoxAll n hor l)).symm

lemma fArr_fn_eq_between (hn : good n) (hs1 : r₁ ≤ s) (hs2 : s ≤ r₂) (hs2h : r₂ ≤ hor)
    (hnoW : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (r₂ : ℝ))) :
    PriceSample.fArr n b s hor l bp = PriceSample.fArr n b r₁ hor l bp :=
  fArr_eq_of_pval_eq
    (fun y => dA_eq_between hn hs1 hs2 hs2h hnoW y)
    (fun y => dJ_eq_between hn hs1 hs2 hs2h hnoW y)

lemma labAt_fn_eq_between (hn : good n) (hs1 : r₁ ≤ s) (hs2 : s ≤ r₂) (hs2h : r₂ ≤ hor)
    (hnoW : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (r₂ : ℝ))) :
    PriceSample.labAt n b s hor l bp = PriceSample.labAt n b r₁ hor l bp :=
  labAt_eq_of_fArr_eq (fArr_fn_eq_between hn hs1 hs2 hs2h hnoW)
    (fun y => dA_eq_between hn hs1 hs2 hs2h hnoW y)
    (fun y => dJ_eq_between hn hs1 hs2 hs2h hnoW y)

lemma hMax_eq_between_mem (hn : good n) (hs1 : r₁ ≤ s) (hs2 : s ≤ r₂) (hs2h : r₂ ≤ hor)
    (hnoG : ∀ r ∈ ringTimesSet n hor (gConeBox n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (r₂ : ℝ))) {y : ℤ} (hyJ : y ∈ gConeBox n hor l) :
    PriceSample.hMax n b s y = PriceSample.hMax n b r₁ y := by
  have hs2r : (s : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hs2
  have hno1 : ∀ r ∈ ringTimesSet n hor (gConeBox n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (s : ℝ)) := by
    intro r hr ⟨h1, h2⟩
    exact hnoG r hr ⟨h1, le_trans h2 hs2r⟩
  apply congrArg sSup
  apply congrArg Set.range
  funext x
  exact (pval_leftWindow_eq_between (b := b) hn hs1 (le_trans hs2 hs2h) _ hno1 x y hyJ).symm

lemma shiftArr_fArr_eq_bot_of_not_mem {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool}
    {y : ℤ} (h1 : F y = ⊥) (h2 : F (y + 1) = ⊥) :
    PriceSample.shiftArr F lab y = ⊥ := by
  unfold PriceSample.shiftArr
  rw [h1, h2]
  split_ifs <;> simp

lemma pArr_eq_bot_of_not_mem_gConeBox (hn : good n) (hr₁h : r₁ ≤ hor)
    {y : ℤ} (hy : y ∉ gConeBox n hor l) :
    PArr n b r₁ hor l bp y = ⊥ := by
  have hS : {z : ℤ | PriceSample.fArr n b r₁ hor l bp z ≠ ⊥} ⊆
      (winBoxAll n hor l : Set ℤ) := by
    intro z hz
    by_contra hnot
    exact hz (PriceTable.fArr_bot_of_not_mem_reach hn l bp
      (fun hmem => hnot (reachFinSet_subset_winBoxAll hn b hr₁h l hmem)))
  have hyW : y ∉ winBoxAll n hor l := fun hmem =>
    hy (Finset.mem_union_left _ hmem)
  have hy1W : y + 1 ∉ winBoxAll n hor l := by
    intro hmem
    apply hy
    apply Finset.mem_union_right
    rw [Finset.mem_image]
    exact ⟨y + 1, hmem, by ring⟩
  have hf1 : PriceSample.fArr n b r₁ hor l bp y = ⊥ := by
    by_contra hne
    exact hyW (Finset.mem_coe.mp (hS hne))
  have hf2 : PriceSample.fArr n b r₁ hor l bp (y + 1) = ⊥ := by
    by_contra hne
    exact hy1W (Finset.mem_coe.mp (hS hne))
  exact shiftArr_fArr_eq_bot_of_not_mem hf1 hf2

/-- `gBot` is constant on `[r₁, r₂]` when cone ring times avoid `(r₁, r₂]`. -/
lemma gBot_eq_between (hn : good n) (hr₁h : r₁ ≤ hor) (hs1 : r₁ ≤ s) (hs2 : s ≤ r₂)
    (hs2h : r₂ ≤ hor)
    (hnoW : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (r₂ : ℝ)))
    (hnoG : ∀ r ∈ ringTimesSet n hor (gConeBox n hor l),
      ¬ ((r₁ : ℝ) < r ∧ r ≤ (r₂ : ℝ))) :
    gBot n b s hor l bp = gBot n b r₁ hor l bp := by
  have hPA : PArr n b s hor l bp = PArr n b r₁ hor l bp :=
    shiftArr_eq_of_fArr_lab_eq (fArr_fn_eq_between hn hs1 hs2 hs2h hnoW)
      (labAt_fn_eq_between hn hs1 hs2 hs2h hnoW)
  have hfun : (fun y => PArr n b s hor l bp y + PriceSample.hMax n b s y) =
      (fun y => PArr n b r₁ hor l bp y + PriceSample.hMax n b r₁ y) := by
    funext y
    rw [hPA]
    by_cases hyJ : y ∈ gConeBox n hor l
    · rw [hMax_eq_between_mem hn hs1 hs2 hs2h hnoG hyJ]
    · have hb2 := pArr_eq_bot_of_not_mem_gConeBox (b := b) (l := l) (bp := bp) hn hr₁h hyJ
      rw [hb2, WithBot.bot_add, WithBot.bot_add]
  change sSup _ = sSup _
  exact congrArg sSup (congrArg Set.range hfun)

end Constancy

end TetrominoDeposition.Exchange.PriceIdentity
