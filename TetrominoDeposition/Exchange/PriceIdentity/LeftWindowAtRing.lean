/-
Le Chen. Left-window pval update across a ring time u via cut_max and bridge values.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.BridgeBox
public import TetrominoDeposition.Exchange.PriceIdentity.Coalescence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma pval_leftWindow_of_gap {n : Counts} {b : Bits} (hn : good n)
    {hor u s s' : Time} (hsu : s < u) (hss' : s < s') (hs'u : s' < u) (huh : u ≤ hor)
    {a w y_out : ℤ} (hra : ring n a u)
    {s₀ : Time} {F : Finset ℤ}
    (havoid : ∀ v, s₀ < v → v < u → ∀ a ∈ F, ¬ ring n a v)
    (hs0 : s₀ < s)
    (hwF : w ∈ F)
    (hZmemF : ∀ z, passage n (marks b) s u w z ≠ ⊥ → z ∈ F)
    (hFc : ∀ c ∈ readers (cell (b (a, leftLim (n a) u))), a + c ∈ F) :
    PriceSample.pval n b s hor w y_out =
      max (PriceSample.pval n b u hor w y_out)
        (PriceSample.pval n b s u w a + PriceSample.pval n b u hor a y_out) := by
  classical
  have hu0 : (0 : Time) < u := hra.1
  have hs₀s' : s₀ < s' := lt_trans hs0 hss' 
  have hbridge_not_ring (z : ℤ) (hz : ¬ ring n z u) :
      PriceSample.pval n b s u w z = if w = z then (0 : WithBot ℝ) else ⊥ := by
    by_cases hwz : w = z
    · subst w
      rw [ite_eq_left rfl]
      have hp_eq := pval_Ioc_not_ring_eq (b := b) (s := s) (u := u) (s' := s') (x := z) (y := z)
        hz (le_of_lt hs'u) (fun v hv0 hvu => havoid v (lt_trans hs₀s' hv0) hvu z hwF)
      rw [hp_eq]
      have hquiet := pval_quiet_window_eq (b := b) hn.1 hu0 havoid hs0 hss' hs'u
        (x := z) (y := z) hwF
      rw [hquiet, ite_eq_left rfl]
    · by_cases hp_ne : passage n (marks b) s u w z ≠ ⊥
      · have hzF : z ∈ F := hZmemF z hp_ne
        have hp_eq := pval_Ioc_not_ring_eq (b := b) (s := s) (u := u) (s' := s') (x := w) (y := z)
          hz (le_of_lt hs'u) (fun v hv0 hvu => havoid v (lt_trans hs₀s' hv0) hvu z hzF)
        rw [hp_eq, ite_eq_right hwz,
          pval_quiet_window_eq (b := b) hn.1 hu0 havoid hs0 hss' hs'u
            (x := w) (y := z) hzF, ite_eq_right hwz]
      · have hp_bot : passage n (marks b) s u w z = ⊥ := not_not.mp hp_ne
        have hpv_bot : PriceSample.pval n b s u w z = ⊥ :=
          (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hp_bot
        rw [hpv_bot, ite_eq_right hwz]
  have hcut := pval_cut_max_isGreatest (b := b) hn (le_of_lt hsu) huh (x := w) (y := y_out)
  rw [← hcut.csSup_eq]
  have hB : BddAbove (Set.range (fun z : ℤ =>
      PriceSample.pval n b s u w z + PriceSample.pval n b u hor z y_out)) :=
    ⟨_, by rintro z0 ⟨z, rfl⟩; exact hcut.2 (Set.mem_range_self z)⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z0 ⟨z, rfl⟩
    dsimp only
    by_cases hza : z = a
    · subst z
      exact le_max_right _ _
    · have hzn : ¬ ring n z u := fun hrz => hza (ring_unique_site hn.1 hrz hra)
      rw [hbridge_not_ring z hzn]
      by_cases hwz : w = z
      · subst z
        rw [ite_eq_left rfl, zero_add]
        exact le_max_left _ _
      · rw [ite_eq_right hwz, WithBot.bot_add]
        exact bot_le
  · apply max_le
    · by_cases hwa : w = a
      · subst w
        have hbridge0 : PriceSample.pval n b s u a a = ((1 : ℝ) : WithBot ℝ) := by
          rw [pval_bridge_ring_site (b := b) hn hu0 havoid hs0 hss' hs'u
            (w := a) (z := a) hra hFc]
          rw [sub_self, ite_eq_left (cell_zero_mem _), cell_weight_zero]
          norm_num
        have hle : PriceSample.pval n b u hor a y_out ≤
            PriceSample.pval n b s u a a + PriceSample.pval n b u hor a y_out := by
          rw [hbridge0]
          have h0 : (0 : WithBot ℝ) ≤ ((1 : ℝ) : WithBot ℝ) := by exact_mod_cast (zero_le_one : (0:ℝ) ≤ 1)
          simpa using add_le_add h0 (le_refl (PriceSample.pval n b u hor a y_out))
        have hTa_le : PriceSample.pval n b s u a a + PriceSample.pval n b u hor a y_out ≤
            sSup (Set.range (fun z : ℤ =>
              PriceSample.pval n b s u a z + PriceSample.pval n b u hor z y_out)) :=
          le_csSup hB (Set.mem_range_self a)
        exact le_trans hle hTa_le
      · have hnw : ¬ ring n w u := fun hrw => hwa (ring_unique_site hn.1 hrw hra)
        have hmem : PriceSample.pval n b s u w w + PriceSample.pval n b u hor w y_out ∈
            Set.range (fun z : ℤ =>
              PriceSample.pval n b s u w z + PriceSample.pval n b u hor z y_out) :=
          Set.mem_range_self w
        rw [hbridge_not_ring w hnw, ite_eq_left rfl, zero_add] at hmem
        exact le_csSup hB hmem
    · exact le_csSup hB (Set.mem_range_self a)

lemma exists_leftWindow_jump_below {n : Counts} {b : Bits} (hn : good n) (hex : exactDepth n)
    {hor u : Time} (hu0 : (0 : Time) < u) (huh : u ≤ hor)
    {a w y_out : ℤ} (hra : ring n a u) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u,
      (PriceSample.pval n b s hor w y_out =
        max (PriceSample.pval n b u hor w y_out)
          (PriceSample.pval n b s u w a + PriceSample.pval n b u hor a y_out)) ∧
      (PriceSample.pval n b s u w a =
        (if (w - a) ∈ readers (cell (b (a, leftLim (n a) u)))
          then ((weight (cell (b (a, leftLim (n a) u))) 0 (w - a) : ℝ) : WithBot ℝ)
          else ⊥)) := by
  classical
  obtain ⟨s_ref, _, hs_ref_u⟩ := exists_between hu0
  set K : ℕ := extent (seek .input n outputs inputs s_ref u w) with hK
  set Zbox : Finset ℤ := Finset.Icc (w - 4*(K : ℤ)) (w + 4*(K : ℤ)) with hZbox
  set Rset : Finset ℤ := readers (cell (b (a, leftLim (n a) u))) with hRset
  set F : Finset ℤ := ((Zbox ∪ {a}) ∪ {w}) ∪ (Rset.image (fun c => a + c)) with hF
  have hwF : w ∈ F := by
    rw [hF]
    simp
  have hwZbox : w ∈ Zbox := by
    rw [hZbox, Finset.mem_Icc]
    have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
    omega
  have hZsub : ∀ z, z ∈ Zbox → z ∈ F := by
    intro z hz
    rw [hF]
    simp only [Finset.mem_union]
    tauto
  have hFc : ∀ c ∈ readers (cell (b (a, leftLim (n a) u))), a + c ∈ F := by
    intro c hc
    rw [hF]
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image_of_mem (fun c => a + c) (show c ∈ Rset from hc)
  obtain ⟨s₀, hs₀u, havoid⟩ := exists_low_avoiding_finset hn.1 hu0 F
  have hs_ref_lt : s_ref < u := hs_ref_u
  set s_lo := max s_ref s₀ with hs_lo
  have hslo_u : s_lo < u := by
    apply max_lt hs_ref_lt hs₀u
  refine ⟨s_lo, hslo_u, ?_⟩
  intro s hs
  have hs0' : s₀ < s := lt_of_le_of_lt (le_max_right _ _) hs.1
  have hs_ref_s : s_ref < s := lt_of_le_of_lt (le_max_left _ _) hs.1
  have hsu : s < u := hs.2
  obtain ⟨s', hss', hs'u⟩ := exists_between hsu
  refine ⟨?_, ?_⟩
  · refine pval_leftWindow_of_gap (b := b) hn hsu hss' hs'u huh hra havoid hs0' hwF ?_ hFc
    intro z hz_ne
    apply hZsub
    obtain ⟨q, -, hqmem⟩ := optimal_weight (b := marks b) hn (le_of_lt hsu) hz_ne
    obtain ⟨cs, hcs⟩ := hqmem
    have hlen := length_le_ref_of_route (bM := marks b) hex (le_of_lt hsu)
      (le_of_lt hs_ref_s) hcs
    have hlenK : cs.length ≤ K := by
      rw [hK]
      exact hlen
    have hd := (route_bounds n (marks b) s u z cs w q hcs).1
    have hd' := abs_le.mp hd
    rw [hZbox, Finset.mem_Icc]
    have hKz : (cs.length : ℤ) ≤ (K : ℤ) := by exact_mod_cast hlenK
    omega
  · exact pval_bridge_ring_site (b := b) hn hu0 havoid hs0' hss' hs'u (w := w) (z := a) hra hFc

end TetrominoDeposition.Exchange.PriceIdentity
