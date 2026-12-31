/-
Le Chen. Uniform box for winSites and constancy of posA / posJ between cone ring times.
-/

module
public import TetrominoDeposition.Exchange.PriceTable.TimeGrid
public import TetrominoDeposition.Exchange.PriceTable.TimePassage
public import TetrominoDeposition.Exchange.PriceTable.PosMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable Speed.AffineTails

def siteBoxRad (n : Counts) (hor : Time) (y : ℤ) : ℤ :=
  4 * (scoreDepth n y (initialWindow hor) .output : ℤ)

lemma siteBoxRad_nonneg (n : Counts) (hor : Time) (y : ℤ) : 0 ≤ siteBoxRad n hor y := by
  unfold siteBoxRad
  positivity

def winBoxA (n : Counts) (hor : Time) (l : Ordered.Offers) : Finset ℤ :=
  Finset.univ.biUnion (fun k : Fin l.size =>
    Finset.Icc (l.site k - siteBoxRad n hor (l.site k)) (l.site k + siteBoxRad n hor (l.site k)))

def winBoxJ (n : Counts) (hor : Time) (l : Ordered.Offers) : Finset ℤ :=
  Finset.Icc (l.j - siteBoxRad n hor l.j) (l.j + siteBoxRad n hor l.j)

def winBoxAll (n : Counts) (hor : Time) (l : Ordered.Offers) : Finset ℤ :=
  winBoxA n hor l ∪ winBoxJ n hor l

lemma site_mem_winBoxAll (n : Counts) (hor : Time) (l : Ordered.Offers) (k : Fin l.size) :
    l.site k ∈ winBoxAll n hor l := by
  have hB := siteBoxRad_nonneg n hor (l.site k)
  apply Finset.mem_union.mpr
  left
  unfold winBoxA
  rw [Finset.mem_biUnion]
  exact ⟨k, Finset.mem_univ k, by rw [Finset.mem_Icc]; constructor <;> omega⟩

lemma jSite_mem_winBoxAll (n : Counts) (hor : Time) (l : Ordered.Offers) :
    l.j ∈ winBoxAll n hor l := by
  have hB := siteBoxRad_nonneg n hor l.j
  apply Finset.mem_union.mpr
  right
  unfold winBoxJ
  rw [Finset.mem_Icc]
  constructor <;> omega

lemma abs_sub_le_of_passage_ne_bot {n : Counts} (hn : good n) {b : Bits} {s hor : Time}
    (hsh : s ≤ hor) {w y : ℤ} (hp : passage n (marks b) s hor w y ≠ ⊥) :
    |w - y| ≤ siteBoxRad n hor y := by
  have hne : (weightsAt n (marks b) s hor w y).Nonempty := by
    by_contra h
    have hemp : weightsAt n (marks b) s hor w y = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    unfold passage at hp
    rw [hemp] at hp
    simp at hp
  obtain ⟨q, cs, hcs⟩ := hne
  have hdist : |w - y| ≤ 4 * (cs.length : ℤ) :=
    (route_bounds n (marks b) s hor y cs w q hcs).1
  have hlen := route_len_le_of_good hn hcs
  have hlenZ : (cs.length : ℤ) ≤ (scoreDepth n y (initialWindow hor) .output : ℤ) := by
    exact_mod_cast hlen
  have h4 := mul_le_mul_of_nonneg_left hlenZ (by norm_num : (0:ℤ) ≤ 4)
  exact le_trans hdist h4

lemma winA_mem_winBoxAll {n : Counts} (hn : good n) {b : Bits} {hor s : Time}
    (hsh : s ≤ hor) {l : Ordered.Offers} {w : ℤ}
    (hw : w ∈ PriceSample.winSitesA n b hor l s) : w ∈ winBoxAll n hor l := by
  obtain ⟨k, hk⟩ := pval2_ne_bot_of_winA hn hw
  have hdist := abs_sub_le_of_passage_ne_bot hn hsh hk
  rw [abs_le] at hdist
  apply Finset.mem_union.mpr
  left
  unfold winBoxA
  rw [Finset.mem_biUnion]
  exact ⟨k, Finset.mem_univ k, by rw [Finset.mem_Icc]; constructor <;> omega⟩

lemma winJ_mem_winBoxAll {n : Counts} (hn : good n) {b : Bits} {hor s : Time}
    (hsh : s ≤ hor) {l : Ordered.Offers} {w : ℤ}
    (hw : w ∈ PriceSample.winSitesJ n b hor l s) : w ∈ winBoxAll n hor l := by
  have hk := pval2_ne_bot_of_winJ hn hw
  have hdist := abs_sub_le_of_passage_ne_bot hn hsh hk
  rw [abs_le] at hdist
  apply Finset.mem_union.mpr
  right
  unfold winBoxJ
  rw [Finset.mem_Icc]
  have hB := siteBoxRad_nonneg n hor l.j
  constructor <;> omega

lemma passage_leftWindow_eq_between {n : Counts} {b : Bits} (hn : good n) {hor s₁ s₂ : Time}
    (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (J : Finset ℤ)
    (hno : ∀ r ∈ ringTimesSet n hor J, ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ)))
    (x w : ℤ) (hwJ : w ∈ J) :
    passage n (marks b) 0 s₁ x w = passage n (marks b) 0 s₂ x w :=
  passage_eq_right_end_good (b := marks b) (s := hor) (a := 0) (J := J) hn bot_le hs12 hs2 hno x w hwJ

lemma passage_rightWindow_eq_between {n : Counts} {b : Bits} (hn : good n) {hor s₁ s₂ : Time}
    (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (J : Finset ℤ)
    (hno : ∀ r ∈ ringTimesSet n hor J, ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ)))
    (w y : ℤ) (hyJ : y ∈ J) :
    passage n (marks b) s₁ hor w y = passage n (marks b) s₂ hor w y := by
  have hu12 : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs12
  have hu2t : (s₂ : ℝ) ≤ (hor : ℝ) := by exact_mod_cast hs2
  have hc1 : Real.toNNReal (s₁ : ℝ) = s₁ := by
    exact_mod_cast Real.coe_toNNReal (s₁ : ℝ) s₁.coe_nonneg
  have hc2 : Real.toNNReal (s₂ : ℝ) = s₂ := by
    exact_mod_cast Real.coe_toNNReal (s₂ : ℝ) s₂.coe_nonneg
  have h := passage_eq_all_of_no_ring_good (b := marks b) (t := hor) (J := J) hn
    s₁.coe_nonneg hu12 hu2t hno w y hyJ
  rw [hc1, hc2] at h
  exact h

lemma winSitesA_eq_between {n : Counts} {b : Bits} (hn : good n) {hor s₁ s₂ : Time}
    (hs1 : s₁ ≤ hor) (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (l : Ordered.Offers)
    (hno : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ))) :
    PriceSample.winSitesA n b hor l s₁ = PriceSample.winSitesA n b hor l s₂ := by
  apply Set.ext
  intro w
  constructor
  · intro hw
    have hwJ : w ∈ winBoxAll n hor l := winA_mem_winBoxAll hn hs1 hw
    obtain ⟨k, x, heq⟩ := hw
    have hp1 : PriceSample.pval n b 0 s₁ x w = PriceSample.pval n b 0 s₂ x w := by
      unfold PriceSample.pval
      rw [passage_leftWindow_eq_between hn hs12 hs2 (winBoxAll n hor l) hno x w hwJ]
    have hp2 : PriceSample.pval n b s₁ hor w (l.site k) =
        PriceSample.pval n b s₂ hor w (l.site k) := by
      unfold PriceSample.pval
      rw [passage_rightWindow_eq_between hn hs12 hs2 (winBoxAll n hor l) hno w (l.site k)
        (site_mem_winBoxAll n hor l k)]
    refine ⟨k, x, ?_⟩
    rw [hp1, hp2] at heq
    exact heq
  · intro hw
    have hwJ : w ∈ winBoxAll n hor l := winA_mem_winBoxAll hn hs2 hw
    obtain ⟨k, x, heq⟩ := hw
    have hp1 : PriceSample.pval n b 0 s₁ x w = PriceSample.pval n b 0 s₂ x w := by
      unfold PriceSample.pval
      rw [passage_leftWindow_eq_between hn hs12 hs2 (winBoxAll n hor l) hno x w hwJ]
    have hp2 : PriceSample.pval n b s₁ hor w (l.site k) =
        PriceSample.pval n b s₂ hor w (l.site k) := by
      unfold PriceSample.pval
      rw [passage_rightWindow_eq_between hn hs12 hs2 (winBoxAll n hor l) hno w (l.site k)
        (site_mem_winBoxAll n hor l k)]
    refine ⟨k, x, ?_⟩
    rw [hp1, hp2]
    exact heq

lemma winSitesJ_eq_between {n : Counts} {b : Bits} (hn : good n) {hor s₁ s₂ : Time}
    (hs1 : s₁ ≤ hor) (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (l : Ordered.Offers)
    (hno : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ))) :
    PriceSample.winSitesJ n b hor l s₁ = PriceSample.winSitesJ n b hor l s₂ := by
  apply Set.ext
  intro w
  constructor
  · intro hw
    have hwJ : w ∈ winBoxAll n hor l := winJ_mem_winBoxAll hn hs1 hw
    obtain ⟨x, heq⟩ := hw
    have hp1 : PriceSample.pval n b 0 s₁ x w = PriceSample.pval n b 0 s₂ x w := by
      unfold PriceSample.pval
      rw [passage_leftWindow_eq_between hn hs12 hs2 (winBoxAll n hor l) hno x w hwJ]
    have hp2 : PriceSample.pval n b s₁ hor w l.j = PriceSample.pval n b s₂ hor w l.j := by
      unfold PriceSample.pval
      rw [passage_rightWindow_eq_between hn hs12 hs2 (winBoxAll n hor l) hno w l.j
        (jSite_mem_winBoxAll n hor l)]
    refine ⟨x, ?_⟩
    rw [hp1, hp2] at heq
    exact heq
  · intro hw
    have hwJ : w ∈ winBoxAll n hor l := winJ_mem_winBoxAll hn hs2 hw
    obtain ⟨x, heq⟩ := hw
    have hp1 : PriceSample.pval n b 0 s₁ x w = PriceSample.pval n b 0 s₂ x w := by
      unfold PriceSample.pval
      rw [passage_leftWindow_eq_between hn hs12 hs2 (winBoxAll n hor l) hno x w hwJ]
    have hp2 : PriceSample.pval n b s₁ hor w l.j = PriceSample.pval n b s₂ hor w l.j := by
      unfold PriceSample.pval
      rw [passage_rightWindow_eq_between hn hs12 hs2 (winBoxAll n hor l) hno w l.j
        (jSite_mem_winBoxAll n hor l)]
    refine ⟨x, ?_⟩
    rw [hp1, hp2]
    exact heq

lemma posA_eq_between {n : Counts} {b : Bits} (hn : good n) {hor s₁ s₂ : Time}
    (hs1 : s₁ ≤ hor) (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (l : Ordered.Offers)
    (hno : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ))) :
    PriceSample.posA n b hor l s₁ = PriceSample.posA n b hor l s₂ := by
  unfold PriceSample.posA
  rw [winSitesA_eq_between hn hs1 hs12 hs2 l hno]

lemma posJ_eq_between {n : Counts} {b : Bits} (hn : good n) {hor s₁ s₂ : Time}
    (hs1 : s₁ ≤ hor) (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ hor) (l : Ordered.Offers)
    (hno : ∀ r ∈ ringTimesSet n hor (winBoxAll n hor l),
      ¬ ((s₁ : ℝ) < r ∧ r ≤ (s₂ : ℝ))) :
    PriceSample.posJ n b hor l s₁ = PriceSample.posJ n b hor l s₂ := by
  unfold PriceSample.posJ
  rw [winSitesJ_eq_between hn hs1 hs12 hs2 l hno]

end TetrominoDeposition.Exchange.PriceIdentity
