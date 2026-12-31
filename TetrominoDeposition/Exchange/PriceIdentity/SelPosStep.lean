/-
Le Chen. Step rule for selPos across a launch time u: below u the position is
either unchanged (no ring at the current site) or shifted by the parent offset
at the ring, with offset in {-1,0,1} and zero on S marks.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.PosAFromSel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma selected_snd1 (n : Counts) (C : Parents) (w : Set Time) (y : ℤ) :
    (selected n C w y).2.1 = y + ((selected n C w y).1).sum := by
  unfold selected
  split <;> simp [wordValue]

lemma selPos_eq_start_of_Ioc {n : Counts} {b : Bits} (hn : good n) {hor r s : Time}
    (hsr : s ≤ r) (hrh : r ≤ hor) (y : ℤ) :
    selPos n b hor s y =
      (selected n (rParents n b hor) (Ioc s r) (selPos n b hor r y)).2.1 := by
  have hBdd : BddAbove (Ioc s hor) := ⟨hor, fun t ht => ht.2⟩
  obtain ⟨hfol, hroute, hmono, hcmp, hcat⟩ :=
    Cell.parentSelection.1 n hn b (rParents n b hor) (rParents_legal hn) (Ioc s hor) hBdd
  have hcatA := hcat (Ioc s r) (Ioc r hor) (Set.Ioc_union_Ioc_eq_Ioc hsr hrh).symm
    (fun u hu v hv => lt_of_le_of_lt hu.2 hv.1)
  exact (hcatA y).2.1

lemma selPos_at_hor {n : Counts} {b : Bits} (hn : good n) (hor : Time) (y : ℤ) :
    selPos n b hor hor y = y := by
  have hIcc : Ioc hor hor = (∅ : Set Time) := by ext t; simp
  have hBdd : BddAbove (Ioc hor hor) := ⟨hor, fun t ht => ht.2⟩
  obtain ⟨hfol, -, -, -, -⟩ :=
    Cell.parentSelection.1 n hn b (rParents n b hor) (rParents_legal hn) (Ioc hor hor) hBdd
  have h0 : follows n (rParents n b hor) (Ioc hor hor) y [] := by
    intro v hv
    exact absurd hv.2 (not_le_of_gt hv.1)
  have hlist := (hfol y []).mp h0
  have hsum := selected_snd1 n (rParents n b hor) (Ioc hor hor) y
  rw [← hlist] at hsum
  change (selected n (rParents n b hor) (Ioc hor hor) y).2.1 = y
  simpa using hsum

lemma rParents_three (n : Counts) (b : Bits) (hor : Time) (z : ℤ) (k : ℕ) :
    rParents n b hor (z, k) = 0 ∨ rParents n b hor (z, k) = 1 ∨
      rParents n b hor (z, k) = -1 := by
  unfold rParents bestParents
  dsimp only
  cases b (z, k) <;> unfold bestMove <;> dsimp only
  all_goals split_ifs <;> simp_all

lemma rParents_zero_of_not_E (n : Counts) (b : Bits) (hor : Time) (z : ℤ) (k : ℕ)
    (hb : b (z, k) = false) : rParents n b hor (z, k) = 0 := by
  unfold rParents bestParents
  dsimp only
  rw [hb]
  rfl

/-- Common lower bound `s₀ < u` excluding rings of two sites on `(s₀, u)`. -/
lemma exists_low_avoiding_rings {n : Counts} (hn : good n) {u : Time} (hu0 : 0 < u)
    (z₁ z₂ : ℤ) :
    ∃ s₀ : Time, s₀ < u ∧ ∀ v : Time, s₀ < v → v < u → ¬ ring n z₁ v ∧ ¬ ring n z₂ v := by
  let R : Set Time := {t | t < u ∧ (ring n z₁ t ∨ ring n z₂ t)}
  have hfin' : R.Finite := by
    have h1 := (hn.1 z₁).2.2.2.1 u
    have h2 := (hn.1 z₂).2.2.2.1 u
    apply Set.Finite.subset (h1.union h2)
    intro t ht
    rcases ht.2 with h | h
    · exact Or.inl ⟨ht.1.le, h⟩
    · exact Or.inr ⟨ht.1.le, h⟩
  by_cases hemp : hfin'.toFinset.Nonempty
  · refine ⟨hfin'.toFinset.max' hemp, ?_, ?_⟩
    · rw [Finset.max'_lt_iff]
      intro y hy
      exact ((Set.Finite.mem_toFinset hfin').mp hy).1
    · intro v hv0 hvu
      have hle : ∀ w ∈ hfin'.toFinset, w ≤ hfin'.toFinset.max' hemp :=
        fun w hw => Finset.le_max' _ w hw
      constructor
      · intro hr
        have hmem : v ∈ hfin'.toFinset := (Set.Finite.mem_toFinset hfin').mpr ⟨hvu, Or.inl hr⟩
        exact absurd (hle v hmem) (not_le_of_gt hv0)
      · intro hr
        have hmem : v ∈ hfin'.toFinset := (Set.Finite.mem_toFinset hfin').mpr ⟨hvu, Or.inr hr⟩
        exact absurd (hle v hmem) (not_le_of_gt hv0)
  · refine ⟨0, hu0, ?_⟩
    intro v _ hvu
    have hnot : v ∉ hfin'.toFinset := fun hm => hemp ⟨_, hm⟩
    constructor
    · intro hr
      exact hnot ((Set.Finite.mem_toFinset hfin').mpr ⟨hvu, Or.inl hr⟩)
    · intro hr
      exact hnot ((Set.Finite.mem_toFinset hfin').mpr ⟨hvu, Or.inr hr⟩)

lemma selPos_step_noRing {n : Counts} {b : Bits} (hn : good n) {hor u : Time}
    (hu0 : 0 < u) (hu : u ≤ hor) {y : ℤ}
    (hnr : ¬ ring n (selPos n b hor u y) u) :
    ∃ s₀ : Time, s₀ < u ∧ ∀ s : Time, s ∈ Ioo s₀ u →
      selPos n b hor s y = selPos n b hor u y := by
  obtain ⟨s₀, hs0u, havoid⟩ := exists_low_avoiding_rings hn hu0
    (selPos n b hor u y) (selPos n b hor u y)
  refine ⟨s₀, hs0u, ?_⟩
  intro s hs
  have hsu : s < u := hs.2
  have hstart := selPos_eq_start_of_Ioc (b := b) hn hsu.le hu y
  have hBdd : BddAbove (Ioc s u) := ⟨u, fun t ht => ht.2⟩
  obtain ⟨hfol, -, -, -, -⟩ :=
    Cell.parentSelection.1 n hn b (rParents n b hor) (rParents_legal hn) (Ioc s u) hBdd
  have hf := (hfol (selPos n b hor u y)
    (selected n (rParents n b hor) (Ioc s u) (selPos n b hor u y)).1).mpr rfl
  cases hcs : (selected n (rParents n b hor) (Ioc s u) (selPos n b hor u y)).1 with
  | nil =>
    rw [hstart, selected_snd1, hcs]
    simp
  | cons c cs' =>
    exfalso
    rw [hcs, follows] at hf
    obtain ⟨t, ht_w, hrt, -, -, -⟩ := hf
    have htu_eq : t = u := by
      by_contra hne
      exact (havoid t (lt_trans hs.1 ht_w.1) (lt_of_le_of_ne ht_w.2 hne)).1 hrt
    subst t
    exact hnr hrt

lemma selPos_step_ring {n : Counts} {b : Bits} (hn : good n) {hor u : Time}
    (hu0 : 0 < u) (hu : u ≤ hor) {y : ℤ}
    (hr : ring n (selPos n b hor u y) u) :
    ∃ s₀ : Time, s₀ < u ∧ ∀ s : Time, s ∈ Ioo s₀ u →
      selPos n b hor s y = selPos n b hor u y +
        rParents n b hor (selPos n b hor u y, leftLim (n (selPos n b hor u y)) u) := by
  obtain ⟨s₀, hs0u, havoid⟩ := exists_low_avoiding_rings hn hu0
    (selPos n b hor u y)
    (selPos n b hor u y + rParents n b hor (selPos n b hor u y, leftLim (n (selPos n b hor u y)) u))
  refine ⟨s₀, hs0u, ?_⟩
  intro s hs
  have hsu : s < u := hs.2
  have hstart := selPos_eq_start_of_Ioc (b := b) hn hsu.le hu y
  have hBdd : BddAbove (Ioc s u) := ⟨u, fun t ht => ht.2⟩
  obtain ⟨hfol, -, -, -, -⟩ :=
    Cell.parentSelection.1 n hn b (rParents n b hor) (rParents_legal hn) (Ioc s u) hBdd
  have hf := (hfol (selPos n b hor u y)
    (selected n (rParents n b hor) (Ioc s u) (selPos n b hor u y)).1).mpr rfl
  cases hcs : (selected n (rParents n b hor) (Ioc s u) (selPos n b hor u y)).1 with
  | nil =>
    exfalso
    rw [hcs, follows] at hf
    exact hf u ⟨hsu, le_rfl⟩ hr
  | cons c cs' =>
    rw [hcs, follows] at hf
    obtain ⟨t, ht_w, hrt, -, hc_eq, htail⟩ := hf
    have htu_eq : t = u := by
      by_contra hne
      exact (havoid t (lt_trans hs.1 ht_w.1) (lt_of_le_of_ne ht_w.2 hne)).1 hrt
    subst t
    have hwI : (Ioc s u) ∩ Iio u = Ioo s u := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
    rw [hwI, hc_eq] at htail
    have hcs'_nil : cs' = [] := by
      cases cs' with
      | nil => rfl
      | cons c₂ cs'' =>
        exfalso
        rw [follows] at htail
        obtain ⟨t₂, ht₂w, hr₂, -, -, -⟩ := htail
        exact (havoid t₂ (lt_trans hs.1 ht₂w.1) ht₂w.2).2 hr₂
    subst hcs'_nil
    rw [hstart, selected_snd1, hcs, hc_eq]
    simp

end TetrominoDeposition.Exchange.PriceIdentity
