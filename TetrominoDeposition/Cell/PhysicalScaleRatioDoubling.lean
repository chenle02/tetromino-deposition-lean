/-
Le Chen. From a uniform good-group probability and IntervalPenalty / flatRisk tails to a
positive-probability simultaneous sample, and hence a scale doubling b(J t) > 2 b(t). Book,
Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioCuts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace PhysicalScaleRatio

/-- There are `J > 1` and `t₂ ≥ 1` such that `2 * Bf t < Bf (J * t)` for all `t ≥ t₂`. -/
lemma doubling_of_inputs {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {v Bf : ℝ → ℝ}
    {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M)
    (hBpos : ∀ s : ℝ, 0 < s → 0 < Bf s)
    (hmono : MonotoneOn Bf (Ioi 0))
    (hFB : FixedTailBounds.{u} α v Bf)
    (hSS : ScaleShortfallInput.{u} α v Bf) :
    ∃ J : ℝ, 1 < J ∧ ∃ t₂ : ℝ, 1 ≤ t₂ ∧
      ∀ t : ℝ, t₂ ≤ t → 2 * Bf t < Bf (J * t) := by
  classical
  have hFBcopy := hFB
  obtain ⟨hDir, t₀p, C, c, hC, hc, hall⟩ := hFBcopy
  have hsp := hall Ω P N M hM
  have hIP := hsp.1
  have hflat := hsp.2.1
  have hflatW : ∀ (t s : Time) (y : ℤ) (z : ℝ), t₀p ≤ (t : ℝ) → (s : ℝ) ≤ (t : ℝ) →
      1 ≤ z → flatRisk P N M (v 0) s y (z * Bf (t : ℝ)) (z * (Bf (t : ℝ)) ^ 2) ≤
        C * Real.exp (-(c * z)) := by
    intro t s y z ht1 hst hz
    exact hflat t ht1 s (time_le hst) y z hz
  obtain ⟨t₀b, δ, η, hδ, hη, hblkrest⟩ := block_prob_witnesses hSS hFB hBpos hM
  have heps0 : 0 < min (η / 4) (1 / 32 : ℝ) := by
    apply lt_min
    · linarith
    · norm_num
  have hepsη : min (η / 4) (1 / 32 : ℝ) ≤ η := by
    have h := min_le_left (η / 4) (1 / 32 : ℝ)
    linarith
  have heps4 : min (η / 4) (1 / 32 : ℝ) ≤ 1 / 4 := by
    have h := min_le_right (η / 4) (1 / 32 : ℝ)
    linarith
  have hcpos : 0 < 1 / 4 - 2 * min (η / 4) (1 / 32 : ℝ) := by
    have h := min_le_right (η / 4) (1 / 32 : ℝ)
    linarith
  obtain ⟨z_L, hzL1, hzLexp⟩ :=
    exists_large_exp_bound (C := C) (c := c) (τ := 1 / 20) (L := 1) hc (by norm_num)
  obtain ⟨u_pen, hu1, huExp⟩ :=
    exists_large_exp_bound (C := C) (c := c) (τ := 1 / 20) (L := 1) hc (by norm_num)
  obtain ⟨M0_p, hM0L, hM0exp⟩ := exists_intervalPenalty_band_union_small
    (C := C) (c := c) (α := min (η / 4) (1 / 32 : ℝ) / 2) (τ := 1 / 10)
    hC hc (by linarith) (by norm_num) 1
  have hM0p : 1 + min (η / 4) (1 / 32 : ℝ) / 2 ≤ M0_p :=
    le_trans (le_max_right 1 _) hM0L
  obtain ⟨K0, hK0gt⟩ := exists_nat_gt ((2 * M0_p + 2 * u_pen + 2 * z_L) / δ)
  obtain ⟨K, hK0le, hK2⟩ : ∃ K : ℕ, K0 ≤ K ∧ 2 ≤ K :=
    ⟨max K0 2, le_max_left _ _, le_max_right _ _⟩
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK2
  have hKposR : (0 : ℝ) < K := by
    have : (0 : ℕ) < K := by omega
    exact_mod_cast this
  have hKcast : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0le
  have hKgt : (2 * M0_p + 2 * u_pen + 2 * z_L) / δ < (K : ℝ) := lt_of_lt_of_le hK0gt hKcast
  have hKprod := (div_lt_iff₀ hδ).mp hKgt
  have hKcond : 2 * M0_p + 2 * u_pen - (K : ℝ) * δ < -(2 * z_L) := by
    nlinarith [hKprod]
  obtain ⟨Mp, hMp, hAall⟩ := hblkrest (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) heps0 hKposR
  obtain ⟨Ra, hRadef⟩ : ∃ r : ℝ, r = (2 * M0_p + 2 * u_pen + (K : ℝ) * Mp + 2 * z_L) /
      (1 / 4 - 2 * min (η / 4) (1 / 32 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨A, hAlo, hAgt⟩ : ∃ A : ℝ, 1 ≤ A ∧ Ra < A := by
    refine ⟨max 1 (Ra + 1), le_max_left _ _, ?_⟩
    have h1 : Ra < Ra + 1 := by linarith
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  have hAcond : 2 * M0_p + 2 * u_pen + (K : ℝ) * Mp -
      (1 / 4 - 2 * min (η / 4) (1 / 32 : ℝ)) * A < -(2 * z_L) := by
    rw [hRadef] at hAgt
    have hmul := (div_lt_iff₀ hcpos).mp hAgt
    nlinarith [hmul]
  obtain ⟨p, t₁, hp, ht₁, hblk⟩ := hAall A hAlo
  have ht_fix_nn : (0 : ℝ) ≤ max t₁ t₀b := by
    have h1 := le_max_left t₁ t₀b
    linarith
  obtain ⟨t_fix, ht_fixval⟩ : ∃ t : Time, (t : ℝ) = max t₁ t₀b :=
    ⟨⟨max t₁ t₀b, ht_fix_nn⟩, rfl⟩
  have hfixge : max t₁ t₀b ≤ (t_fix : ℝ) := by rw [ht_fixval]
  have hblock_fix : ∀ a : Time, p / 2 ≤ P.real
      (blockMeasSet N M (v 0) (Bf (t_fix : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) a (a + t_fix)) :=
    hblk t_fix hfixge
  have ht_fix_pos : (0 : ℝ) ≤ (t_fix : ℝ) := by
    rw [ht_fixval]
    exact ht_fix_nn
  have hgroup_fix := groupGoodEv_prob_ge hM (v 0) (Bf (t_fix : ℝ)) δ η A Mp
    (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) t_fix t_fix K ht_fix_pos 0 hp hblock_fix
  have hq0 : 0 < (p / 2) ^ K := by positivity
  have hqle1 : (p / 2) ^ K ≤ 1 := le_trans hgroup_fix (probReal_le_one _)
  have hTpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 - (p / 2) ^ K by linarith)
    (show (1 : ℝ) - (p / 2) ^ K < 1 by linarith)
  have hev := (tendsto_order.1 hTpow).2 (1 / 10 : ℝ) (by norm_num)
  obtain ⟨L, hLp, hL2⟩ := (hev.and (eventually_ge_atTop 2)).exists
  have hLKge : (4 : ℝ) ≤ (L * K : ℕ) := by
    have hnat : 4 ≤ L * K := by
      have h := Nat.mul_le_mul hL2 hK2
      omega
    exact_mod_cast hnat
  refine ⟨((L * K : ℕ) : ℝ) + 1, by linarith, max (max t₁ t₀b) (max t₀p 1), ?_, ?_⟩
  · exact le_trans (le_max_right t₀p 1) (le_max_right (max t₁ t₀b) (max t₀p 1))
  · intro s hs
    have houter := le_trans (le_max_left (max t₁ t₀b) (max t₀p 1)) hs
    have houter2 := le_trans (le_max_right (max t₁ t₀b) (max t₀p 1)) hs
    have hst₁ : t₁ ≤ s := le_trans (le_max_left t₁ t₀b) houter
    have hst₀b : t₀b ≤ s := le_trans (le_max_right t₁ t₀b) houter
    have hst₀p : t₀p ≤ s := le_trans (le_max_left t₀p 1) houter2
    have hs1 : 1 ≤ s := le_trans (le_max_right t₀p 1) houter2
    have hspos : (0 : ℝ) < s := by linarith
    have hspos0 : (0 : ℝ) ≤ s := hspos.le
    obtain ⟨tt, htt⟩ : ∃ t : Time, (t : ℝ) = s := ⟨⟨s, hspos0⟩, rfl⟩
    have ht0 : (0 : ℝ) ≤ (tt : ℝ) := by rw [htt]; exact hspos0
    have htpos : (0 : ℝ) < (tt : ℝ) := by rw [htt]; exact hspos
    have hBscpos : 0 < Bf (tt : ℝ) := hBpos _ htpos
    have htth : max t₁ t₀b ≤ (tt : ℝ) := by
      rw [htt, max_le_iff]
      exact ⟨hst₁, hst₀b⟩
    have hblock_t : ∀ a : Time, p / 2 ≤ P.real
        (blockMeasSet N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) a (a + tt)) :=
      hblk tt htth
    have hgroup_t : ∀ i : ℕ, (p / 2) ^ K ≤
        P.real (groupGoodEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K i) :=
      fun i => groupGoodEv_prob_ge hM (v 0) (Bf (tt : ℝ)) δ η A Mp
        (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K ht0 i hp hblock_t
    have hno := no_group_prob_le hM (v 0) (Bf (tt : ℝ)) δ η A Mp
      (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L ht0 hgroup_t
    have hno10 : P.real (⋂ i ∈ Finset.range L,
        (groupGoodEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K i)ᶜ) ≤
        (1 / 10 : ℝ) := by
      exact le_trans hno hLp.le
    have hTTtop_le : tt ≤ gridTime tt tt (L * K) := by
      simpa using gridTime_le (u := tt) (t := tt) ht0 (show (0 : ℕ) ≤ L * K by omega)
    have hTTtop_real : (tt : ℝ) ≤ ((gridTime tt tt (L * K) : Time) : ℝ) := by
      exact_mod_cast hTTtop_le
    have hTtop_t0 : t₀p ≤ ((gridTime tt tt (L * K) : Time) : ℝ) := by linarith
    have hTtop_pos : 0 < Bf ((gridTime tt tt (L * K) : Time) : ℝ) :=
      hBpos _ (lt_of_lt_of_le htpos hTTtop_real)
    obtain ⟨Ttop, hTtopEq⟩ : ∃ T : Time, T = gridTime tt tt (L * K) := ⟨_, rfl⟩
    have hTtop_real' : (tt : ℝ) ≤ (Ttop : ℝ) := by rw [hTtopEq]; exact hTTtop_real
    have hTtop_t0' : t₀p ≤ (Ttop : ℝ) := by rw [hTtopEq]; exact hTtop_t0
    have hTtop_pos' : 0 < Bf (Ttop : ℝ) := by rw [hTtopEq]; exact hTtop_pos
    have hTval : (Ttop : ℝ) = (((L * K : ℕ) : ℝ) + 1) * s := by
      rw [hTtopEq, gridTime_real, htt]
      push_cast
      ring
    by_contra hcon
    have hBTtop_le : Bf (Ttop : ℝ) ≤ 2 * Bf (tt : ℝ) := by
      rw [hTval, htt]
      exact le_of_not_gt hcon
    have hPFgood : ∀ i : ℕ, i < L → 1 - (1 / 10 : ℝ) ≤
        P.real (prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p)
          (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (i * K))) := by
      intro i hiL
      have hti : tt ≤ gridTime tt tt (i * K) := by
        simpa using gridTime_le (u := tt) (t := tt) ht0 (show (0 : ℕ) ≤ i * K by omega)
      have htiR : (tt : ℝ) ≤ ((gridTime tt tt (i * K) : Time) : ℝ) := by exact_mod_cast hti
      have hlo_pos : (0 : ℝ) < ((gridTime tt tt (i * K) : Time) : ℝ) := by linarith
      have hBlo : Bf (tt : ℝ) ≤ Bf ((gridTime tt tt (i * K) : Time) : ℝ) :=
        hmono (show (tt : ℝ) ∈ Ioi (0 : ℝ) from htpos)
          (show ((gridTime tt tt (i * K) : Time) : ℝ) ∈ Ioi (0 : ℝ) from hlo_pos) htiR
      have hlo_top : gridTime tt tt (i * K) ≤ Ttop := by
        rw [hTtopEq]
        apply gridTime_le ht0
        exact Nat.mul_le_mul_right K (by omega)
      have hlo_topR : ((gridTime tt tt (i * K) : Time) : ℝ) ≤ (Ttop : ℝ) := by exact_mod_cast hlo_top
      have hBhi : Bf ((gridTime tt tt (i * K) : Time) : ℝ) ≤ Bf (Ttop : ℝ) :=
        hmono (show ((gridTime tt tt (i * K) : Time) : ℝ) ∈ Ioi (0 : ℝ) from hlo_pos)
          (show (Ttop : ℝ) ∈ Ioi (0 : ℝ) from lt_of_lt_of_le htpos hTtop_real')
          hlo_topR
      have hth : t₀p ≤ ((gridTime tt tt (i * K) : Time) : ℝ) := by linarith
      exact prefixHeight_prob_ge_of_M0 hM hIP hC hc hth hBscpos hBlo
        (le_trans hBhi hBTtop_le) heps0 hM0p hM0exp
    have hUbounds := stop_union_and_fail_bounds hM (v 0) (Bf (tt : ℝ)) δ η A Mp
      (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) tt tt K L ht0 hno10 hPFgood
    have hlowmeas : MeasurableSet (lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop) :=
      lowerHeightSet_measurable hM _ _ _ _
    have hzL0 : (0 : ℝ) ≤ z_L := by linarith
    have hzscale : z_L * Bf (Ttop : ℝ) ≤ (2 * z_L) * Bf (tt : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hBTtop_le hzL0
      nlinarith [h]
    have hLHprob : 1 - C * Real.exp (-(c * z_L)) ≤
        P.real (lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop) :=
      lowerHeightSet_prob_ge (v := v) (B := Bf) hM hTtop_t0' hzL1 hBscpos hTtop_pos' hflatW hzscale
    have hsumlow := measureReal_add_measureReal_compl (μ := P) hlowmeas
    have hProb1 : P.real (Set.univ : Set Ω) = 1 := by simp
    rw [hProb1] at hsumlow
    have hlowc_le : P.real ((lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop)ᶜ) ≤ (1 / 20 : ℝ) := by linarith
    have hSufProb : P.real (suffixPenaltyBad N M (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop) ≤ C * Real.exp (-(c * u_pen)) :=
      suffixPenaltyBad_prob_le hM hIP hTtop_t0' hTtop_pos' hBscpos hBTtop_le hu1
    have hsufb_le : P.real (suffixPenaltyBad N M (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop) ≤ (1 / 20 : ℝ) := by linarith
    have hng_zero : P.real {ω : Ω | ¬ good (N ω)} = 0 := real_not_good_eq_zero hM
    have hsub : (⋃ idx ∈ Finset.range L, (StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx)) ⊆ ({ω : Ω | ∃ idx ∈ Finset.range L, ω ∈ (StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∧ ω ∈ (prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))) ∧ suffixPenaltyBound (N ω) (marks (M ω)) (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop ∧ ω ∈ (lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop) ∧ good (N ω)} ∪ ((⋃ idx ∈ Finset.range L, ((StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∩ ((prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))))ᶜ)) ∪ ((suffixPenaltyBad N M (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop) ∪ (((lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop)ᶜ) ∪ {ω : Ω | ¬ good (N ω)})))) := by
      intro ω hω
      obtain ⟨idx, hidxU⟩ := Set.mem_iUnion.mp hω
      obtain ⟨hidxL, hStopU⟩ := Set.mem_iUnion.mp hidxU
      by_cases hPF : ω ∈ (prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K)))
      · by_cases hsufb : ω ∈ (suffixPenaltyBad N M (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop)
        · exact Or.inr (Or.inr (Or.inl hsufb))
        · by_cases hlowc : ω ∈ ((lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop)ᶜ)
          · exact Or.inr (Or.inr (Or.inr (Or.inl hlowc)))
          · by_cases hg : good (N ω)
            · have hsim : ω ∈ {ω : Ω | ∃ idx ∈ Finset.range L, ω ∈ (StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∧ ω ∈ (prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))) ∧ suffixPenaltyBound (N ω) (marks (M ω)) (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop ∧ ω ∈ (lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop) ∧ good (N ω)} := by
                refine ⟨idx, hidxL, hStopU, hPF, ?_, ?_, hg⟩
                · exact suffixPenalty_of_not_bad hsufb
                · by_contra hnot
                  exact hlowc hnot
              exact Or.inl hsim
            · exact Or.inr (Or.inr (Or.inr (Or.inr hg)))
      · have hfail : ω ∈ (⋃ idx ∈ Finset.range L, ((StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∩ ((prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))))ᶜ)) := by
          apply Set.mem_iUnion.mpr
          exact ⟨idx, Set.mem_iUnion.mpr ⟨hidxL, hStopU, hPF⟩⟩
        exact Or.inr (Or.inl hfail)
    have hUmono := measureReal_mono (μ := P) hsub
    have hu_s1 := measureReal_union_le (μ := P) {ω : Ω | ∃ idx ∈ Finset.range L, ω ∈ (StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∧ ω ∈ (prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))) ∧ suffixPenaltyBound (N ω) (marks (M ω)) (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop ∧ ω ∈ (lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop) ∧ good (N ω)} ((⋃ idx ∈ Finset.range L, ((StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∩ ((prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))))ᶜ)) ∪ ((suffixPenaltyBad N M (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop) ∪ (((lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop)ᶜ) ∪ {ω : Ω | ¬ good (N ω)})))
    have hu_s2 := measureReal_union_le (μ := P) (⋃ idx ∈ Finset.range L, ((StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∩ ((prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))))ᶜ)) ((suffixPenaltyBad N M (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop) ∪ (((lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop)ᶜ) ∪ {ω : Ω | ¬ good (N ω)}))
    have hu_s3 := measureReal_union_le (μ := P) (suffixPenaltyBad N M (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop) (((lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop)ᶜ) ∪ {ω : Ω | ¬ good (N ω)})
    have hu_s4 := measureReal_union_le (μ := P) ((lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop)ᶜ) {ω : Ω | ¬ good (N ω)}
    have hUfst := hUbounds.1
    have hFail := hUbounds.2
    have hpos : 0 < P.real {ω : Ω | ∃ idx ∈ Finset.range L, ω ∈ (StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∧ ω ∈ (prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))) ∧ suffixPenaltyBound (N ω) (marks (M ω)) (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop ∧ ω ∈ (lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop) ∧ good (N ω)} := by
      linarith
    have hSne : ({ω : Ω | ∃ idx ∈ Finset.range L, ω ∈ (StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∧ ω ∈ (prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))) ∧ suffixPenaltyBound (N ω) (marks (M ω)) (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop ∧ ω ∈ (lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop) ∧ good (N ω)} : Set Ω).Nonempty := by
      by_contra hne
      have he : ({ω : Ω | ∃ idx ∈ Finset.range L, ω ∈ (StopEv N M (v 0) (Bf (tt : ℝ)) δ η A Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) tt tt K L idx) ∧ ω ∈ (prefixHeightFlowSet N M (v 0) (Bf (tt : ℝ)) (2 * M0_p) (min (η / 4) (1 / 32 : ℝ)) (gridTime tt tt (idx * K))) ∧ suffixPenaltyBound (N ω) (marks (M ω)) (v 0) (Bf (tt : ℝ)) (2 * u_pen) Ttop ∧ ω ∈ (lowerHeightSet N M (v 0) (Bf (tt : ℝ)) (2 * z_L) Ttop) ∧ good (N ω)} : Set Ω) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [he] at hpos
      simp at hpos
    obtain ⟨ω, hωS⟩ := hSne
    obtain ⟨i, hiL, hStop, hPF, hsuf, hlow, hgood⟩ := hωS
    rw [StopEv] at hStop
    have hG := hStop.1
    have hiLlt : i < L := Finset.mem_range.mp hiL
    have hTop_g : gridTime tt tt (i * K + K) ≤ Ttop := by
      rw [hTtopEq]
      apply gridTime_le ht0
      have heq : i * K + K = (i + 1) * K := by ring
      rw [heq]
      exact Nat.mul_le_mul_right K (by omega)
    have hpref_g : ∀ y : ℤ, flow realStep (N ω) (marks (M ω)) 0 (fun _ => 0) (gridTime tt tt (i * K)) y ≤
        ((gridTime tt tt (i * K) : Time) : ℝ) * (v 0) + (2 * M0_p) * Bf (tt : ℝ) +
          min (η / 4) (1 / 32 : ℝ) * |(y : ℝ)| / Bf (tt : ℝ) := by
      intro y
      exact Set.mem_iInter.mp hPF y
    have hlow_g : -((2 * z_L) * Bf (tt : ℝ)) ≤ height (N ω) (M ω) Ttop 0 0 - (Ttop : ℝ) * (v 0) := hlow
    have hblk_g : ∀ j, j < K →
        shortfallWinBound (N ω) (marks (M ω)) (v 0) (Bf (tt : ℝ)) δ η
          (gridTime tt tt (i * K + j)) (gridTime tt tt (i * K + (j + 1))) A ∧
        upperPathBound (N ω) (marks (M ω)) (v 0) (Bf (tt : ℝ)) Mp (min (η / 4) (1 / 32 : ℝ)) (K : ℝ)
          (gridTime tt tt (i * K + j)) (gridTime tt tt (i * K + (j + 1))) := by
      intro j hj
      have hsub2 : ω ∈ blockMeasSet N M (v 0) (Bf (tt : ℝ)) δ η A Mp
          (min (η / 4) (1 / 32 : ℝ)) (K : ℝ) (gridTime tt tt (i * K + j))
          (gridTime tt tt (i * K + (j + 1))) := by
        have h1 := Set.mem_iInter.mp hG j
        exact Set.mem_iInter.mp h1 (Finset.mem_range.mpr hj)
      exact (blockMeasSet_mem_iff (N := N) (M := M) hgood hBscpos hη).mp hsub2
    exact group_path_false hgood (v 0) (Bf (tt : ℝ)) δ η A Mp (2 * M0_p) (2 * u_pen) (2 * z_L)
      (min (η / 4) (1 / 32 : ℝ)) tt tt Ttop K i ht0 hBscpos hδ hη heps0.le hepsη heps4 hcpos hK1
      hKcond hAcond hTop_g hpref_g hlow_g hsuf hblk_g

end PhysicalScaleRatio

end TetrominoDeposition.Cell
