/-
Le Chen. Two pieces for the sum over the sites at a fixed cut: the E launches cancel when
no entry of A stands left of an entry of j, and the prices with a tie lie in one countable
set, whatever the clocks, the cut and the site are.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.LabelBridge
public import TetrominoDeposition.Exchange.PriceIdentity.PassEnv

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- Without a boundary the E launches after the translation match those before it. -/
lemma E_sum_sub_eq_zero {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {H : ℤ → WithBot ℝ} {S : Finset ℤ}
    (hSF : ∀ y, fOf dA dJ bp y ≠ ⊥ → y ∈ S)
    (hSP : ∀ ell, PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) ell ≠ ⊥ → ell ∈ S)
    (hOrd : LabelOrd (labOf dA dJ bp))
    (hno : ∀ z, ¬ (labOf dA dJ bp z = some true ∧ labOf dA dJ bp (z + 1) = some false)) :
    ∑ a ∈ S, (WithBot.unbotD 0 (kBotJ true a (fOf dA dJ bp) H (labOf dA dJ bp)) -
      WithBot.unbotD 0 (gvBot true a (fOf dA dJ bp) H (labOf dA dJ bp))) = 0 := by
  set FF := fOf dA dJ bp
  set LB := labOf dA dJ bp
  set G0 := WithBot.unbotD 0 (gSup (PriceSample.shiftArr FF LB) H) with hG0
  obtain ⟨himg, hinj, hFmem, hPmem⟩ :=
    filter_image_eq (S := S) (dA := dA) (dJ := dJ) (bp := bp) hSF hSP hOrd
  have h := reindex_sum_sub
    (kr := fun ell => WithBot.unbotD 0 (kBotJ true ell FF H LB))
    (gr := fun y => WithBot.unbotD 0 (gvBot true y FF H LB)) (G0 := G0) (img := imgF LB)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun x hx hxp => by
      have hPx : PriceSample.shiftArr FF LB x = ⊥ := by
        by_contra hne
        exact hxp ((hPmem x).mpr hne)
      simp only [kBotJ_eq_gSup_of_P_bot hPx, hG0])
    (fun y hy hyf => by
      have hyF : FF y = ⊥ := by
        by_contra hne
        exact hyf ((hFmem y).mpr hne)
      simp only [gvBot_eq_gSup_of_f_bot hyF, hG0]) himg hinj
  have hz : ∀ y ∈ S.filter (fun y => FF y ≠ ⊥),
      WithBot.unbotD 0 (kBotJ true (imgF LB y) FF H LB) -
        WithBot.unbotD 0 (gvBot true y FF H LB) = 0 := by
    intro y hy
    have hyF : FF y ≠ ⊥ := (hFmem y).mp hy
    rw [sub_eq_zero]
    congr 1
    by_cases hty : LB y = some true
    · have himgy : imgF LB y = y - 1 := by simp [imgF, hty]
      rw [himgy]
      exact gSup_congr (E_pair_out_true hOrd hty (fun hf => hno y ⟨hty, hf⟩) hyF)
    · have hyLab : LB y = some false := (labOf_cases_of_fOf_ne hyF).resolve_left hty
      have himgy : imgF LB y = y := by simp [imgF, hty]
      rw [himgy]
      refine gSup_congr (E_pair_out_false hOrd hyLab (fun ht => hno (y - 1) ⟨ht, ?_⟩) hyF)
      rw [sub_add_cancel]
      exact hyLab
  rw [Finset.sum_eq_zero hz] at h
  refine Eq.trans ?_ h
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => (sub_sub_sub_cancel_right _ _ _).symm

/-- The prices at which some offer of the list can tie with the singleton. -/
def tiePrices (l : Ordered.Offers) : Set ℝ :=
  Set.range fun p : Fin l.size × ℤ => l.offer p.1 + (p.2 : ℝ)

lemma tiePrices_countable (l : Ordered.Offers) : (tiePrices l).Countable :=
  Set.countable_range _

lemma tiePrices_ae (l : Ordered.Offers) : ∀ᵐ bp : ℝ, bp ∉ tiePrices l :=
  (tiePrices_countable l).ae_notMem volume

section Values
variable {n : Counts} {b : Bits} {r hor : Time} {l : Ordered.Offers}

lemma pval_int {s t : Time} {x y : ℤ} {v : ℝ}
    (h : PriceSample.pval n b s t x y = (v : WithBot ℝ)) : ∃ q : ℤ, v = q := by
  cases hp : passage n (marks b) s t x y with
  | bot =>
    unfold PriceSample.pval at h
    rw [hp] at h
    exact absurd h.symm (WithBot.coe_ne_bot)
  | coe q => exact ⟨q, (WithBot.coe_injective ((pval_coe_of_passage_coe hp).symm.trans h)).symm⟩

lemma dA_val {y : ℤ} {v : ℝ} (h : PriceSample.dA n b r hor l y = (v : WithBot ℝ)) :
    ∃ (k : Fin l.size) (q : ℤ), v = l.offer k + q := by
  unfold PriceSample.dA at h
  rcases (Finset.univ : Finset (Fin l.size)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sup_empty] at h
    exact absurd h.symm WithBot.coe_ne_bot
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup _ hne (fun k : Fin l.size =>
      ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b r hor y (l.site k))
    rw [hk] at h
    have hp : PriceSample.pval n b r hor y (l.site k) ≠ ⊥ := fun hb => by
      rw [hb, WithBot.add_bot] at h
      exact WithBot.coe_ne_bot h.symm
    obtain ⟨w, hw⟩ := WithBot.ne_bot_iff_exists.1 hp
    obtain ⟨q, hq⟩ := pval_int hw.symm
    refine ⟨k, q, ?_⟩
    rw [← hw, ← WithBot.coe_add, WithBot.coe_inj] at h
    rw [← h, hq]

/-- A list arrival minus a singleton arrival is a tie price. -/
lemma sub_mem_ties {y y' : ℤ} {v w : ℝ} (hv : PriceSample.dA n b r hor l y = (v : WithBot ℝ))
    (hw : PriceSample.dJ n b r hor l y' = (w : WithBot ℝ)) : v - w ∈ tiePrices l := by
  obtain ⟨k, q, rfl⟩ := dA_val hv
  obtain ⟨q', rfl⟩ := pval_int hw
  exact ⟨(k, q - q'), by push_cast; ring⟩

/-- The finite tie sets of all cuts and sites lie in the one countable set. -/
lemma tieSetU_subset (a : ℤ) (L : Finset ℤ) :
    tieSetU (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) a L ⊆ tiePrices l := by
  intro p hp
  obtain ⟨y, _, h⟩ := Set.mem_iUnion₂.1 hp
  rcases h with ⟨_, _, h1, h2, rfl⟩ | ⟨_, _, h1, h2, rfl⟩ | ⟨_, _, h1, h2, rfl⟩ |
    ⟨_, _, h1, h2, rfl⟩
  all_goals exact sub_mem_ties h1 h2

/-- Off the tie prices the two entries at a boundary differ. -/
lemma boundary_ne {bp : ℝ} (hbp : bp ∉ tiePrices l) {z : ℤ}
    (ht : labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp z = some true)
    (hf : labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp (z + 1) =
      some false) :
    fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp z ≠
      fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp (z + 1) := by
  intro heq
  have h1 := fOf_ne_bot_of_lab_true ht
  have h2 := (BelowMeas.labVal_true_iff _ _ bp).1 ht
  have h3 : ¬ labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp (z + 1) =
      some true := by rw [hf]; simp
  have h4 : PriceSample.dA n b r hor l (z + 1) <
      PriceSample.dJ n b r hor l (z + 1) + (bp : WithBot ℝ) := by
    by_contra hlt
    exact h3 ((BelowMeas.labVal_true_iff _ _ bp).2 ⟨fOf_ne_bot_of_lab_false hf, hlt⟩)
  unfold fOf at heq h1
  rw [max_eq_left (not_lt.1 h2.2)] at heq h1
  rw [max_eq_right h4.le] at heq
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.1 h1
  have hj : PriceSample.dJ n b r hor l (z + 1) ≠ ⊥ := fun hb => by
    rw [hb, WithBot.bot_add] at heq
    exact h1 heq
  obtain ⟨w, hw⟩ := WithBot.ne_bot_iff_exists.1 hj
  rw [← hv, ← hw, ← WithBot.coe_add, WithBot.coe_inj] at heq
  have hb : bp = v - w := by linarith
  exact hbp (hb ▸ sub_mem_ties hv.symm hw.symm)

end Values

end TetrominoDeposition.Exchange.PriceIdentity
