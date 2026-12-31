/-
Le Chen. weightsAt updates when the upper cut u is crossed by one launch,
using route_window_site and finite-site quiet gaps below u.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.OneRingPassage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma weightsAt_eq_of_site_window {n : Counts} {b : Bits} {s t t' : Time} {x y : ℤ}
    (hwin : ∀ v, ring n y v → (v ∈ Ioc s t ↔ v ∈ Ioc s t')) :
    weightsAt n (marks b) s t x y = weightsAt n (marks b) s t' x y := by
  ext q
  constructor
  · rintro ⟨cs, hcs⟩
    exact ⟨cs, (PriceTable.DoubleRing.route_window_site hwin).mp hcs⟩
  · rintro ⟨cs, hcs⟩
    exact ⟨cs, (PriceTable.DoubleRing.route_window_site hwin).mpr hcs⟩

lemma weightsAt_Ioc_not_ring_eq {n : Counts} {b : Bits} {s u s' : Time} {x y : ℤ}
    (hnr : ¬ ring n y u) (hss' : s' ≤ u)
    (hquiet : ∀ v, s' < v → v < u → ¬ ring n y v) :
    weightsAt n (marks b) s u x y = weightsAt n (marks b) s s' x y := by
  apply weightsAt_eq_of_site_window
  intro v hr
  constructor
  · rintro ⟨hv1, hv2⟩
    refine ⟨hv1, ?_⟩
    rcases lt_or_eq_of_le hv2 with hlt | heq
    · by_contra hvs'
      exact (hquiet v (lt_of_not_ge hvs') hlt hr).elim
    · subst v
      exact (hnr hr).elim
  · rintro ⟨hv1, hv2⟩
    exact ⟨hv1, le_trans hv2 hss'⟩

lemma exists_low_avoiding_finset {n : Counts} (hreg : regular n) {u : Time} (hu0 : 0 < u)
    (F : Finset ℤ) :
    ∃ s₀ : Time, s₀ < u ∧ ∀ v : Time, s₀ < v → v < u → ∀ a ∈ F, ¬ ring n a v := by
  classical
  let R : Set Time := {t : Time | t < u ∧ ∃ a ∈ F, ring n a t}
  have hR : R.Finite := by
    have hU : (⋃ a ∈ (F : Set ℤ), {t : Time | t ≤ u ∧ ring n a t}).Finite := by
      apply Set.Finite.biUnion F.finite_toSet
      intro a _
      exact (hreg a).2.2.2.1 u
    apply Set.Finite.subset hU
    intro t ht
    obtain ⟨htu, a, haF, hra⟩ := ht
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    refine Set.mem_iUnion.mpr ⟨haF, ?_⟩
    exact ⟨le_of_lt htu, hra⟩
  by_cases hemp : hR.toFinset.Nonempty
  · refine ⟨hR.toFinset.max' hemp, ?_, ?_⟩
    · rw [Finset.max'_lt_iff]
      intro t ht
      exact ((Set.Finite.mem_toFinset hR).mp ht).1
    · intro v hv0 hvu a haF hr
      have hmem : v ∈ hR.toFinset := (Set.Finite.mem_toFinset hR).mpr ⟨hvu, a, haF, hr⟩
      have hle := Finset.le_max' _ v hmem
      exact absurd hle (not_le_of_gt hv0)
  · refine ⟨0, hu0, ?_⟩
    intro v _ hvu a haF hr
    have hmem : v ∈ hR.toFinset := (Set.Finite.mem_toFinset hR).mpr ⟨hvu, a, haF, hr⟩
    exact hemp ⟨v, hmem⟩

lemma weightsAt_Ioc_at_ring_eq {n : Counts} {b : Bits} {s u s' : Time} {x_in y : ℤ}
    (hsu : s < u) (hr : ring n y u) (_hss' : s < s') (hs'u : s' < u)
    {F : Finset ℤ}
    (hFc : ∀ c ∈ readers (cell (b (y, leftLim (n y) u))), y + c ∈ F)
    (hquietF : ∀ v, s' < v → v < u → ∀ a ∈ F, ¬ ring n a v) :
    weightsAt n (marks b) s u x_in y =
      {z : ℤ | ∃ c ∈ (readers (cell (b (y, leftLim (n y) u))) : Set ℤ),
        ∃ k ∈ weightsAt n (marks b) s s' x_in (y + c),
          z = weight (cell (b (y, leftLim (n y) u))) 0 c + k} := by
  have hwin (c : ℤ) (hc : c ∈ readers (cell (b (y, leftLim (n y) u)))) :
      ∀ v, ring n (y + c) v → (v ∈ Ioo s u ↔ v ∈ Ioc s s') := by
    intro v hrv
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨hv1, ?_⟩
      by_contra hvs'
      exact (hquietF v (lt_of_not_ge hvs') hv2 (y + c) (hFc c hc)) hrv |>.elim
    · rintro ⟨hv1, hv2⟩
      exact ⟨hv1, lt_of_le_of_lt hv2 hs'u⟩
  ext q
  simp only [weightsAt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨cs, hcs⟩
    obtain ⟨c, hc, rest, k, hcs_eq, hq_eq, htail⟩ :=
      (route_Ioc_at_ring hsu hr).mp hcs
    subst cs
    have htail' := (PriceTable.DoubleRing.route_window_site (hwin c hc)).mp htail
    exact ⟨c, hc, k, ⟨rest, htail'⟩, hq_eq⟩
  · rintro ⟨c, hc, k, ⟨rest, hrest⟩, hq_eq⟩
    have htail : Route n (marks b) s (y + c) (Ioo s u) rest x_in k :=
      (PriceTable.DoubleRing.route_window_site (hwin c hc)).mpr hrest
    exact ⟨c :: rest, (route_Ioc_at_ring hsu hr).mpr ⟨c, hc, rest, k, rfl, hq_eq, htail⟩⟩


lemma dtop_eq (S : Set ℤ) :
    PriceTable.DoubleRing.top S =
      if S.Nonempty then ((sSup S : ℤ) : WithBot ℤ) else ⊥ := by
  classical
  unfold PriceTable.DoubleRing.top
  rfl

lemma top_biUnion_add {ι : Type*} (C : Finset ι) (A : ι → Set ℤ) (w : ι → ℤ)
    (hAfin : ∀ i ∈ C, (A i).Finite) :
    PriceTable.DoubleRing.top {z : ℤ | ∃ i ∈ (C : Set ι), ∃ k ∈ A i, z = w i + k} =
      C.sup (fun i => ((w i : ℤ) : WithBot ℤ) + PriceTable.DoubleRing.top (A i)) := by
  classical
  let Z : Set ℤ := {z : ℤ | ∃ i ∈ (C : Set ι), ∃ k ∈ A i, z = w i + k}
  have hZfin : Z.Finite := by
    have heq : Z = ⋃ i ∈ (C : Set ι), (fun k => w i + k) '' A i := by
      ext z
      simp only [Z, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
      tauto
    rw [heq]
    apply Set.Finite.biUnion C.finite_toSet
    intro i hi
    exact (hAfin i (by exact hi)).image _
  change PriceTable.DoubleRing.top Z = _
  simp only [dtop_eq]
  by_cases hZne : Z.Nonempty
  · rw [ite_eq_left hZne]
    have hs_mem : sSup Z ∈ Z := hZne.csSup_mem hZfin
    obtain ⟨i₀, hi₀, k₀, hk₀, hk₀eq⟩ := hs_mem
    have hi₀C : i₀ ∈ C := hi₀
    have hAi₀_ne : (A i₀).Nonempty := ⟨k₀, hk₀⟩
    have hAi₀_fin := hAfin i₀ hi₀C
    have hk₀_le : k₀ ≤ sSup (A i₀) := le_csSup hAi₀_fin.bddAbove hk₀
    have hz_mem' : w i₀ + sSup (A i₀) ∈ Z :=
      ⟨i₀, hi₀, sSup (A i₀), hAi₀_ne.csSup_mem hAi₀_fin, rfl⟩
    have hcast : ((sSup Z : ℤ) : WithBot ℤ) ≤
        (((w i₀ + sSup (A i₀) : ℤ)) : WithBot ℤ) := by
      apply WithBot.coe_le_coe.mpr
      rw [hk₀eq]
      exact add_le_add le_rfl hk₀_le
    have hterm_le : (((w i₀ + sSup (A i₀) : ℤ)) : WithBot ℤ) ≤
        C.sup (fun i => ((w i : ℤ) : WithBot ℤ) + (if (A i).Nonempty then ((sSup (A i) : ℤ) : WithBot ℤ) else ⊥)) := by
      have hle_sup := Finset.le_sup (f := fun i =>
        ((w i : ℤ) : WithBot ℤ) + (if (A i).Nonempty then ((sSup (A i) : ℤ) : WithBot ℤ) else ⊥))
        (show i₀ ∈ C from hi₀C)
      calc (((w i₀ + sSup (A i₀) : ℤ)) : WithBot ℤ) =
            ((w i₀ : ℤ) : WithBot ℤ) + (if (A i₀).Nonempty then ((sSup (A i₀) : ℤ) : WithBot ℤ) else ⊥) := by
              rw [ite_eq_left hAi₀_ne, ← WithBot.coe_add]
        _ ≤ _ := hle_sup
    refine le_antisymm (le_trans hcast hterm_le) ?_
    apply Finset.sup_le
    intro i hi
    by_cases hAi : (A i).Nonempty
    · rw [ite_eq_left hAi, ← WithBot.coe_add]
      apply WithBot.coe_le_coe.mpr
      exact le_csSup hZfin.bddAbove ⟨i, hi, sSup (A i), hAi.csSup_mem (hAfin i hi), rfl⟩
    · rw [ite_eq_right hAi, WithBot.add_bot]
      exact bot_le
  · have hZempty : Z = ∅ := Set.not_nonempty_iff_eq_empty.mp hZne
    rw [ite_eq_right hZne]
    symm
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      by_cases hAi : (A i).Nonempty
      · exfalso
        obtain ⟨k, hk⟩ := hAi
        have hz : w i + k ∈ Z := ⟨i, hi, k, hk, rfl⟩
        rw [hZempty] at hz
        simp at hz
      · rw [ite_eq_right hAi, WithBot.add_bot]
    · exact bot_le

lemma passage_Ioc_at_ring_eq {n : Counts} {b : Bits} {s u s' : Time} {x_in y : ℤ}
    (hn : good n) (hsu : s < u) (hr : ring n y u) (hss' : s < s') (hs'u : s' < u)
    {F : Finset ℤ}
    (hFc : ∀ c ∈ readers (cell (b (y, leftLim (n y) u))), y + c ∈ F)
    (hquietF : ∀ v, s' < v → v < u → ∀ a ∈ F, ¬ ring n a v) :
    passage n (marks b) s u x_in y =
      (readers (cell (b (y, leftLim (n y) u)))).sup (fun c =>
        ((weight (cell (b (y, leftLim (n y) u))) 0 c : ℤ) : WithBot ℤ) +
          passage n (marks b) s s' x_in (y + c)) := by
  classical
  let R := readers (cell (b (y, leftLim (n y) u)))
  let w : ℤ → ℤ := fun c => weight (cell (b (y, leftLim (n y) u))) 0 c
  let A : ℤ → Set ℤ := fun c => weightsAt n (marks b) s s' x_in (y + c)
  have hweq := weightsAt_Ioc_at_ring_eq (b := b) (s := s) (u := u) (x_in := x_in) (y := y)
    hsu hr hss' hs'u hFc hquietF
  have htop := top_biUnion_add R A w (fun c _ => weights_finite (b := marks b) hn hss'.le)
  have hZform : {z : ℤ | ∃ i ∈ (R : Set ℤ), ∃ k ∈ A i, z = w i + k} =
      {z : ℤ | ∃ c ∈ (readers (cell (b (y, leftLim (n y) u))) : Set ℤ),
        ∃ k ∈ weightsAt n (marks b) s s' x_in (y + c),
          z = weight (cell (b (y, leftLim (n y) u))) 0 c + k} := rfl
  rw [hZform] at htop
  have h1 : ∀ q ∈ {z : ℤ | ∃ c ∈ (readers (cell (b (y, leftLim (n y) u))) : Set ℤ),
      ∃ k ∈ weightsAt n (marks b) s s' x_in (y + c),
        z = weight (cell (b (y, leftLim (n y) u))) 0 c + k},
      q ∈ weightsAt n (marks b) s u x_in y := by
    intro q hq
    rw [hweq]
    exact hq
  have h2 : ∀ q ∈ weightsAt n (marks b) s u x_in y, ∃ q' ∈
      {z : ℤ | ∃ c ∈ (readers (cell (b (y, leftLim (n y) u))) : Set ℤ),
        ∃ k ∈ weightsAt n (marks b) s s' x_in (y + c),
          z = weight (cell (b (y, leftLim (n y) u))) 0 c + k}, q ≤ q' := by
    intro q hq
    exact ⟨q, by rw [← hweq]; exact hq, le_rfl⟩
  rw [PriceTable.DoubleRing.passage_top h1 h2, htop]
  apply Finset.sup_congr rfl
  intro c _
  rfl

lemma passage_Ioc_not_ring_eq {n : Counts} {b : Bits} {s u s' : Time} {x y : ℤ}
    (hnr : ¬ ring n y u) (hss' : s' ≤ u)
    (hquiet : ∀ v, s' < v → v < u → ¬ ring n y v) :
    passage n (marks b) s u x y = passage n (marks b) s s' x y := by
  unfold passage
  rw [weightsAt_Ioc_not_ring_eq (b := b) hnr hss' hquiet]

end TetrominoDeposition.Exchange.PriceIdentity
