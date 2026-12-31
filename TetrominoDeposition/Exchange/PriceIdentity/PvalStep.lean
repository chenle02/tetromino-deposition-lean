/-
Le Chen. pval (WithBot ℝ) one-launch window updates and the hMax max-plus step.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.PassageOneStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma wbMap_int_max (a b : WithBot ℤ) :
    WithBot.map (fun w : ℤ => (w : ℝ)) (max a b) =
      max (WithBot.map (fun w : ℤ => (w : ℝ)) a)
        (WithBot.map (fun w : ℤ => (w : ℝ)) b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (wbMapInt_le h)]
  · rw [max_eq_left h, max_eq_left (wbMapInt_le h)]

lemma wbMap_int_finset_sup {ι : Type*} (C : Finset ι) (g : ι → WithBot ℤ) :
    WithBot.map (fun w : ℤ => (w : ℝ)) (C.sup g) =
      C.sup (fun i => WithBot.map (fun w : ℤ => (w : ℝ)) (g i)) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert i C hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    exact wbMap_int_max (g i) (C.sup g)

lemma pval_Ioc_at_ring_eq {n : Counts} {b : Bits} {s u s' : Time} {x_in y : ℤ}
    (hn : good n) (hsu : s < u) (hr : ring n y u) (hss' : s < s') (hs'u : s' < u)
    {F : Finset ℤ}
    (hFc : ∀ c ∈ readers (cell (b (y, leftLim (n y) u))), y + c ∈ F)
    (hquietF : ∀ v, s' < v → v < u → ∀ a ∈ F, ¬ ring n a v) :
    PriceSample.pval n b s u x_in y =
      (readers (cell (b (y, leftLim (n y) u)))).sup (fun c =>
        ((weight (cell (b (y, leftLim (n y) u))) 0 c : ℝ) : WithBot ℝ) +
          PriceSample.pval n b s s' x_in (y + c)) := by
  rw [WbMeas.pval_eq_wbmap, passage_Ioc_at_ring_eq (b := b) hn hsu hr hss' hs'u hFc hquietF,
    wbMap_int_finset_sup]
  apply Finset.sup_congr rfl
  intro c _
  have hmap_add := pval_map_add
    (((weight (cell (b (y, leftLim (n y) u))) 0 c : ℤ) : WithBot ℤ))
    (passage n (marks b) s s' x_in (y + c))
  rw [WithBot.map_coe] at hmap_add
  rw [hmap_add]
  rw [← WbMeas.pval_eq_wbmap]

lemma pval_Ioc_not_ring_eq {n : Counts} {b : Bits} {s u s' : Time} {x y : ℤ}
    (hnr : ¬ ring n y u) (hss' : s' ≤ u)
    (hquiet : ∀ v, s' < v → v < u → ¬ ring n y v) :
    PriceSample.pval n b s u x y = PriceSample.pval n b s s' x y := by
  rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap,
    passage_Ioc_not_ring_eq (b := b) hnr hss' hquiet]

lemma hMax_at_ring_eq {n : Counts} {b : Bits} {u s' : Time} {y : ℤ}
    (hn : good n) (hu0 : (0 : Time) < u) (hr : ring n y u) (hs'u : s' < u)
    (h0s' : (0 : Time) < s')
    {F : Finset ℤ}
    (hFc : ∀ c ∈ readers (cell (b (y, leftLim (n y) u))), y + c ∈ F)
    (hquietF : ∀ v, s' < v → v < u → ∀ a ∈ F, ¬ ring n a v) :
    PriceSample.hMax n b u y =
      (readers (cell (b (y, leftLim (n y) u)))).sup (fun c =>
        ((weight (cell (b (y, leftLim (n y) u))) 0 c : ℝ) : WithBot ℝ) +
          PriceSample.hMax n b s' (y + c)) := by
  let R := readers (cell (b (y, leftLim (n y) u)))
  let w : ℤ → ℝ := fun c => (weight (cell (b (y, leftLim (n y) u))) 0 c : ℝ)
  let T : ℤ → ℤ → WithBot ℝ := fun x c =>
    ((w c : ℝ) : WithBot ℝ) + PriceSample.pval n b 0 s' x (y + c)
  have hpval (x : ℤ) : PriceSample.pval n b 0 u x y = R.sup (fun c => T x c) :=
    pval_Ioc_at_ring_eq (b := b) hn hu0 hr h0s' hs'u hFc hquietF
  have hT_le_hMax (x c : ℤ) :
      T x c ≤ ((w c : ℝ) : WithBot ℝ) + PriceSample.hMax n b s' (y + c) := by
    apply add_le_add le_rfl
    rw [hMax_eq_sMax n b s' (y + c)]
    exact pval_le_sMax (b := b) hn s' x (y + c)
  change PriceSample.hMax n b u y = R.sup (fun c =>
    ((w c : ℝ) : WithBot ℝ) + PriceSample.hMax n b s' (y + c))
  unfold PriceSample.hMax
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨x, rfl⟩
    dsimp only
    rw [hpval x]
    apply Finset.sup_le
    intro c hc
    exact le_trans (hT_le_hMax x c) (Finset.le_sup (f := fun c =>
      ((w c : ℝ) : WithBot ℝ) + PriceSample.hMax n b s' (y + c)) hc)
  · apply Finset.sup_le
    intro c hc
    obtain ⟨x₀, hx₀⟩ := exists_pval_eq_sMax (b := b) hn s' (y + c)
    have hT_x₀ : T x₀ c ≤ PriceSample.pval n b 0 u x₀ y := by
      rw [hpval x₀]
      exact Finset.le_sup (f := fun c => T x₀ c) hc
    have hh_eq : PriceSample.hMax n b s' (y + c) =
        PriceSample.pval n b 0 s' x₀ (y + c) := by
      rw [hMax_eq_sMax n b s' (y + c), ← hx₀]
    calc
      ((w c : ℝ) : WithBot ℝ) + PriceSample.hMax n b s' (y + c) = T x₀ c := by
        dsimp only [T]
        rw [hh_eq]
      _ ≤ PriceSample.pval n b 0 u x₀ y := hT_x₀
      _ ≤ PriceSample.hMax n b u y := by
        rw [hMax_eq_sMax n b u y]
        exact pval_le_sMax (b := b) hn u x₀ y

end TetrominoDeposition.Exchange.PriceIdentity
