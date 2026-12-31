/-
Le Chen. Construction of the unique clock time u_* of the first separation of
posA and posJ on good clocks when MeetBy holds, with the WinMeetPair witness
and uniqueness at positive horizon launch times.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.CutStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell Speed.AffineTails

def tagrSet (n : Counts) (b : Bits) (hor : Time) (horReal : ℝ) (l : Ordered.Offers) : Set ℝ :=
  {s : ℝ | 0 < s ∧ s ≤ horReal ∧ PriceSample.posA n b hor l (Real.toNNReal s) =
      PriceSample.posJ n b hor l (Real.toNNReal s)}

lemma mem_tagrSet_iff {n : Counts} {b : Bits} {hor : Time} {horReal : ℝ} {l : Ordered.Offers} {s : ℝ} :
    s ∈ tagrSet n b hor horReal l ↔ 0 < s ∧ s ≤ horReal ∧ PriceSample.posA n b hor l (Real.toNNReal s) =
      PriceSample.posJ n b hor l (Real.toNNReal s) := Iff.rfl

lemma exists_right_gap_finite {R : Set ℝ} (hR : R.Finite) (x : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ∈ R, x < r → x + d ≤ r := by
  classical
  set T := hR.toFinset.filter (fun r => x < r) with hT
  by_cases hTne : T.Nonempty
  · refine ⟨T.min' hTne - x, ?_, ?_⟩
    · have hm := Finset.min'_mem T hTne
      simp only [T, Finset.mem_filter] at hm
      linarith [hm.2]
    · intro r hr hrx
      have hrT : r ∈ T := by
        simp only [T, Finset.mem_filter]
        exact ⟨(Set.Finite.mem_toFinset hR).mpr hr, hrx⟩
      have hle := Finset.min'_le T r hrT
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro r hr hrx
    have hrT : r ∈ T := by
      rw [hT, Finset.mem_filter]
      exact ⟨(Set.Finite.mem_toFinset hR).mpr hr, hrx⟩
    exact absurd ⟨r, hrT⟩ hTne

lemma exists_left_gap_finite {R : Set ℝ} (hR : R.Finite) (x : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ∈ R, r < x → r ≤ x - d := by
  classical
  set T := hR.toFinset.filter (fun r => r < x) with hT
  by_cases hTne : T.Nonempty
  · refine ⟨x - T.max' hTne, ?_, ?_⟩
    · have hm := Finset.max'_mem T hTne
      simp only [T, Finset.mem_filter] at hm
      linarith [hm.2]
    · intro r hr hrx
      have hrT : r ∈ T := by
        simp only [T, Finset.mem_filter]
        exact ⟨(Set.Finite.mem_toFinset hR).mpr hr, hrx⟩
      have hle : r ≤ T.max' hTne := Finset.le_max' T r hrT
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro r hr hrx
    have hrT : r ∈ T := by
      rw [hT, Finset.mem_filter]
      exact ⟨(Set.Finite.mem_toFinset hR).mpr hr, hrx⟩
    exact absurd ⟨r, hrT⟩ hTne

lemma toNNReal_le_hor_of_real_le {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal)
    {s : ℝ} (hs0 : 0 ≤ s) (hsh : s ≤ horReal) : Real.toNNReal s ≤ hor := by
  have h1 : ((Real.toNNReal s : Time) : ℝ) ≤ (hor : ℝ) := by
    rw [Real.coe_toNNReal s hs0, hhor]
    exact hsh
  exact_mod_cast h1

/-- Bundled first separation clock time for a meeting by the horizon. -/
lemma exists_uStar_of_meetBy {n : Counts} {b : Bits} {hor : Time} {horReal : ℝ}
    (hn : good n) (hhor : (hor : ℝ) = horReal) (l : Ordered.Offers)
    (hlj : ∀ k : Fin l.size, l.site k < l.j)
    (hMeet : PriceSample.MeetBy n b hor horReal l) :
    ∃ u : Time, 0 < (u : ℝ) ∧ u ≤ hor ∧
      WinMeetPair n b hor l (PriceSample.posA n b hor l u) u (u : ℝ) ∧
      ((ring n (PriceSample.posA n b hor l u) u ∧
          b (PriceSample.posA n b hor l u, leftLim (n (PriceSample.posA n b hor l u)) u) = true) ∨
        (ring n (PriceSample.posA n b hor l u + 1) u ∧
          b (PriceSample.posA n b hor l u + 1,
            leftLim (n (PriceSample.posA n b hor l u + 1)) u) = true)) ∧
      (∀ (z' : ℤ) (r : Time), 0 < (r : ℝ) → r ≤ hor →
        WinMeetPair n b hor l z' r (r : ℝ) →
          r = u ∧ z' = PriceSample.posA n b hor l u) := by
  obtain ⟨q₀, hq₀0, hq₀le, hEqQ⟩ := hMeet
  have hBdd : BddAbove (tagrSet n b hor horReal l) :=
    ⟨horReal, fun s hs => (mem_tagrSet_iff.mp hs).2.1⟩
  have hmemQ : (q₀ : ℝ) ∈ tagrSet n b hor horReal l :=
    mem_tagrSet_iff.mpr ⟨hq₀0, hq₀le, hEqQ⟩
  have hne : (tagrSet n b hor horReal l).Nonempty := ⟨(q₀ : ℝ), hmemQ⟩
  set u := sSup (tagrSet n b hor horReal l) with hu_def
  have hu_le : u ≤ horReal := csSup_le hne (fun s hs => (mem_tagrSet_iff.mp hs).2.1)
  have hu_pos : 0 < u := lt_of_lt_of_le hq₀0 (le_csSup hBdd hmemQ)
  have hAgr_below : ∀ s : ℝ, 0 < s → s < u →
      PriceSample.posA n b hor l (Real.toNNReal s) =
        PriceSample.posJ n b hor l (Real.toNNReal s) := by
    intro s hs0 hsu
    have hex : ∃ t ∈ tagrSet n b hor horReal l, s < t := by
      by_contra h
      have hle : ∀ t ∈ tagrSet n b hor horReal l, t ≤ s :=
        fun t ht => le_of_not_gt (fun hst => h ⟨t, ht, hst⟩)
      exact absurd (csSup_le hne hle) (not_le_of_gt hsu)
    obtain ⟨t, ht, hst⟩ := hex
    have ht0 : 0 ≤ t := le_of_lt (mem_tagrSet_iff.mp ht).1
    have hrt_hor : Real.toNNReal t ≤ hor :=
      toNNReal_le_hor_of_real_le hhor ht0 (mem_tagrSet_iff.mp ht).2.1
    exact posA_posJ_eq_below hn (Real.toNNReal_le_toNNReal (le_of_lt hst)) hrt_hor l hlj
      (mem_tagrSet_iff.mp ht).2.2
  have hNotEqU : PriceSample.posA n b hor l (Real.toNNReal u) ≠
      PriceSample.posJ n b hor l (Real.toNNReal u) := by
    intro hU
    rcases lt_or_eq_of_le hu_le with hu_lt | hu_eq
    · have hRfin := ringTimesSet_finite (t := hor) (J := winBoxAll n hor l) hn.1
      obtain ⟨d, hd0, hdgap⟩ := exists_right_gap_finite hRfin u
      have hmin_lt : u < min horReal (u + d) := by
        apply lt_min hu_lt
        linarith
      obtain ⟨s₂, hus₂, hs₂min⟩ := exists_between hmin_lt
      have hs₂hor : s₂ < horReal := lt_of_lt_of_le hs₂min (min_le_left _ _)
      have hs₂ud : s₂ < u + d := lt_of_lt_of_le hs₂min (min_le_right _ _)
      have hs₂0 : 0 < s₂ := lt_trans hu_pos hus₂
      have hiff := posEq_iff_between (b := b) hn (Real.toNNReal_le_toNNReal (le_of_lt hus₂))
        (toNNReal_le_hor_of_real_le hhor (le_of_lt hs₂0) (le_of_lt hs₂hor)) l (by
          intro r hr hcon
          rw [Real.coe_toNNReal u (le_of_lt hu_pos)] at hcon
          rw [Real.coe_toNNReal s₂ (le_of_lt hs₂0)] at hcon
          have hgu := hdgap r hr hcon.1
          linarith)
      have hAgr_s2 := hiff.mp hU
      have hmem_s2 : s₂ ∈ tagrSet n b hor horReal l :=
        mem_tagrSet_iff.mpr ⟨hs₂0, le_of_lt hs₂hor, hAgr_s2⟩
      exact absurd (le_csSup hBdd hmem_s2) (not_le_of_gt hus₂)
    · have hU_eq_h : Real.toNNReal u = hor := by
        rw [hu_eq, ← hhor]
        exact Real.toNNReal_coe
      rw [hU_eq_h] at hU
      exact (ne_of_lt (posA_posJ_lt_at_hor hn hor l hlj)) hU
  have hu_memR : u ∈ ringTimesSet n hor (winBoxAll n hor l) := by
    by_contra hnotR
    have hRfin := ringTimesSet_finite (t := hor) (J := winBoxAll n hor l) hn.1
    obtain ⟨d, hd0, hdgap⟩ := exists_left_gap_finite hRfin u
    have hL_lt : max 0 (u - d) < u := by
      apply max_lt hu_pos
      linarith
    obtain ⟨s₁, hLs₁, hs₁u⟩ := exists_between hL_lt
    have hs₁0 : 0 < s₁ := lt_of_le_of_lt (le_max_left _ _) hLs₁
    have hiff := posEq_iff_between (b := b) hn (Real.toNNReal_le_toNNReal (le_of_lt hs₁u))
      (toNNReal_le_hor_of_real_le hhor (le_of_lt hu_pos) hu_le) l (by
        intro r hr hcon
        rw [Real.coe_toNNReal s₁ (le_of_lt hs₁0)] at hcon
        rw [Real.coe_toNNReal u (le_of_lt hu_pos)] at hcon
        rcases lt_or_eq_of_le hcon.2 with hrlt | heq
        · have hgu := hdgap r hr hrlt
          linarith [le_max_right 0 (u - d)]
        · rw [heq] at hr
          exact hnotR hr)
    exact hNotEqU (hiff.mp (hAgr_below s₁ hs₁0 hs₁u))
  have hu0_real : (0 : ℝ) < ((Real.toNNReal u : Time) : ℝ) := by
    rw [Real.coe_toNNReal u (le_of_lt hu_pos)]
    exact hu_pos
  have huS_le_hor : Real.toNNReal u ≤ hor :=
    toNNReal_le_hor_of_real_le hhor (le_of_lt hu_pos) hu_le
  have hErat : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ((Real.toNNReal u : Time) : ℝ) →
      PriceSample.posA n b hor l (Real.toNNReal (q : ℝ)) =
        PriceSample.posJ n b hor l (Real.toNNReal (q : ℝ)) := by
    intro q hq0 hqu
    rw [Real.coe_toNNReal u (le_of_lt hu_pos)] at hqu
    exact hAgr_below (q : ℝ) hq0 hqu
  have hu0T : (0 : Time) < Real.toNNReal u := by exact_mod_cast hu0_real
  obtain ⟨hadj, hEl⟩ := cut_adjacent_and_Elaunch hn hu0T huS_le_hor l hlj hErat hNotEqU
  refine ⟨Real.toNNReal u, hu0_real, huS_le_hor, ?_, hEl, ?_⟩
  · exact ⟨rfl, hadj, ⟨1, by norm_num, by
      intro q _ hq0 hqU
      exact hErat q hq0 hqU⟩⟩
  · intro z' r hr0 hrhor hW
    obtain ⟨hAr, hJr, e, he0, hagree⟩ := hW
    have hNotAgrR : PriceSample.posA n b hor l r ≠ PriceSample.posJ n b hor l r := by
      intro hEq
      rw [hAr, hJr] at hEq
      omega
    have hru_ge : u ≤ (r : ℝ) := by
      by_contra hlt
      have hru : (r : ℝ) < u := lt_of_not_ge hlt
      apply hNotAgrR
      have hA := hAgr_below (r : ℝ) hr0 hru
      have hto : Real.toNNReal ((r : ℝ)) = r := Real.toNNReal_coe
      rwa [hto] at hA
    have hrhor_real : (r : ℝ) ≤ horReal := by
      have h1 : ((r : Time) : ℝ) ≤ (hor : ℝ) := by exact_mod_cast hrhor
      rwa [hhor] at h1
    have hru_eq : u = (r : ℝ) := by
      by_contra hne
      have hru_lt : u < (r : ℝ) := lt_of_le_of_ne hru_ge hne
      have hL_lt : max u ((r : ℝ) - (e : ℝ)) < (r : ℝ) := by
        apply max_lt hru_lt
        linarith
      obtain ⟨q, hLq, hqr⟩ := exists_rat_btwn hL_lt
      have hq0 : (0 : ℝ) < (q : ℝ) := lt_trans hu_pos (lt_of_le_of_lt (le_max_left u _) hLq)
      have hqu : u < (q : ℝ) := lt_of_le_of_lt (le_max_left u _) hLq
      have hqre : (r : ℝ) - (e : ℝ) < (q : ℝ) :=
        lt_of_le_of_lt (le_max_right u ((r : ℝ) - (e : ℝ))) hLq
      have hAq := hagree q hqre hq0 hqr
      have hmem_q : (q : ℝ) ∈ tagrSet n b hor horReal l :=
        mem_tagrSet_iff.mpr ⟨hq0, le_trans (le_of_lt hqr) hrhor_real, hAq⟩
      exact absurd (le_csSup hBdd hmem_q) (not_le_of_gt hqu)
    have hr_eq : r = Real.toNNReal u := by
      have hc := congrArg Real.toNNReal hru_eq.symm
      rw [Real.toNNReal_coe] at hc
      exact hc
    refine ⟨hr_eq, ?_⟩
    rw [hr_eq] at hAr
    exact hAr.symm

end TetrominoDeposition.Exchange.PriceIdentity
