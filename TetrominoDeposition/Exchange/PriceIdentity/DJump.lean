/-
Le Chen. dA and dJ updates below a ring time u, as max of old value and
bridge-weighted suffix value.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.RightWindowAtRing

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- Bridge `pval` value from cut site `w` to ring site `a` at ring time `u`. -/
def bridgeAt (n : Counts) (b : Bits) (u : Time) (a w : ℤ) : WithBot ℝ :=
  if (w - a) ∈ readers (cell (b (a, leftLim (n a) u)))
    then ((weight (cell (b (a, leftLim (n a) u))) 0 (w - a) : ℝ) : WithBot ℝ)
    else ⊥

lemma wb_add_max (a b c : WithBot ℝ) : a + max b c = max (a + b) (a + c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add le_rfl h)]
  · rw [max_eq_left h, max_eq_left (add_le_add le_rfl h)]

lemma wb_addSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → WithBot ℝ) (c : WithBot ℝ) :
    c + s.sup f = s.sup (fun i => c + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s hi ih =>
    by_cases hse : s.Nonempty
    · simp only [Finset.sup_insert]
      rw [wb_add_max, ih hse]
    · have hse' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
      subst hse'
      simp

lemma wb_sup_max_two {ι : Type*} (s : Finset ι) (_hs : s.Nonempty)
    (f g : ι → WithBot ℝ) :
    s.sup (fun i => max (f i) (g i)) = max (s.sup f) (s.sup g) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    apply max_le
    · exact le_trans (Finset.le_sup (f := f) hi) (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := g) hi) (le_max_right _ _)
  · apply max_le
    · apply Finset.sup_le
      intro i hi
      exact le_trans (le_max_left (f i) (g i))
        (Finset.le_sup (f := fun i => max (f i) (g i)) hi)
    · apply Finset.sup_le
      intro i hi
      exact le_trans (le_max_right (f i) (g i))
        (Finset.le_sup (f := fun i => max (f i) (g i)) hi)

lemma exists_dA_dJ_jump_below {n : Counts} {b : Bits} (hn : good n) (hex : exactDepth n)
    {hor u : Time} (hu0 : (0 : Time) < u) (huh : u ≤ hor)
    {a : ℤ} (hra : ring n a u) (l : Ordered.Offers)
    (Yfin : Finset ℤ) (hYne : Yfin.Nonempty) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u, ∀ y ∈ Yfin,
      (PriceSample.dA n b s hor l y =
          max (PriceSample.dA n b u hor l y)
            (bridgeAt n b u a y + PriceSample.dA n b u hor l a)) ∧
      (PriceSample.dJ n b s hor l y =
          max (PriceSample.dJ n b u hor l y)
            (bridgeAt n b u a y + PriceSample.dJ n b u hor l a)) := by
  classical
  have hDP : ∀ (w : ℤ) (y_out : ℤ), ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u,
      (PriceSample.pval n b s hor w y_out =
        max (PriceSample.pval n b u hor w y_out)
          (PriceSample.pval n b s u w a + PriceSample.pval n b u hor a y_out)) ∧
      (PriceSample.pval n b s u w a = bridgeAt n b u a w) := by
    intro w y_out
    obtain ⟨s_lo, hsu, hbody⟩ :=
      exists_leftWindow_jump_below (b := b) hn hex hu0 huh hra (w := w) (y_out := y_out)
    refine ⟨s_lo, hsu, fun s hs => ⟨(hbody s hs).1, ?_⟩⟩
    exact (hbody s hs).2
  choose sD hSD using hDP
  set Pairs : Finset (ℤ × Fin l.size) := Yfin ×ˢ (Finset.univ : Finset (Fin l.size)) with hPairs
  set T : Finset Time := (Pairs.image (fun p => sD p.1 (l.site p.2))) ∪
    (Yfin.image (fun y => sD y l.j)) with hT
  have hTne : T.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hYne
    refine ⟨sD y₀ (l.site ⟨0, l.nonempty⟩), ?_⟩
    rw [hT]
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_image.mpr
    exact ⟨(y₀, ⟨0, l.nonempty⟩), Finset.mem_product.mpr ⟨hy₀, Finset.mem_univ _⟩, rfl⟩
  set s_low := T.max' hTne with hs_low
  have hslow_u : s_low < u := by
    rw [hs_low, Finset.max'_lt_iff]
    intro t ht
    rw [hT] at ht
    rcases Finset.mem_union.mp ht with h1 | h2
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h1
      exact (hSD p.1 (l.site p.2)).1
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h2
      exact (hSD y l.j).1
  have hsD_le_site (w : ℤ) (hw : w ∈ Yfin) (k : Fin l.size) :
      sD w (l.site k) ≤ s_low := by
    rw [hs_low]
    apply Finset.le_max'
    rw [hT]
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_image_of_mem (fun p : ℤ × Fin l.size => sD p.1 (l.site p.2))
      (show (w, k) ∈ Pairs from Finset.mem_product.mpr ⟨hw, Finset.mem_univ k⟩)
  have hsD_le_j (w : ℤ) (hw : w ∈ Yfin) : sD w l.j ≤ s_low := by
    rw [hs_low]
    apply Finset.le_max'
    rw [hT]
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image_of_mem (fun y => sD y l.j) hw
  have hU : (Finset.univ : Finset (Fin l.size)).Nonempty := univ_fin_size_nonempty l
  refine ⟨s_low, hslow_u, ?_⟩
  intro s hs y hy
  have hs0_site (k : Fin l.size) : s ∈ Ioo (sD y (l.site k)) u :=
    ⟨lt_of_le_of_lt (hsD_le_site y hy k) hs.1, hs.2⟩
  have hs0_j : s ∈ Ioo (sD y l.j) u :=
    ⟨lt_of_le_of_lt (hsD_le_j y hy) hs.1, hs.2⟩
  constructor
  · unfold PriceSample.dA
    have hpoint (k : Fin l.size) :
        ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b s hor y (l.site k) =
        max (((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b u hor y (l.site k))
          (bridgeAt n b u a y +
            (((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b u hor a (l.site k))) := by
      have hb := (hSD y (l.site k)).2 s (hs0_site k)
      rw [hb.1, wb_add_max]
      have h2eq : ((l.offer k : ℝ) : WithBot ℝ) +
          (PriceSample.pval n b s u y a + PriceSample.pval n b u hor a (l.site k)) =
          bridgeAt n b u a y +
            (((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b u hor a (l.site k)) := by
        rw [hb.2]
        ac_rfl
      rw [h2eq]
    simp_rw [hpoint]
    rw [wb_sup_max_two _ hU]
    congr 1
    rw [← wb_addSup _ hU]
  · show PriceSample.pval n b s hor y l.j =
      max (PriceSample.pval n b u hor y l.j)
        (bridgeAt n b u a y + PriceSample.pval n b u hor a l.j)
    have hb := (hSD y l.j).2 s hs0_j
    rw [hb.1, hb.2]

end TetrominoDeposition.Exchange.PriceIdentity
