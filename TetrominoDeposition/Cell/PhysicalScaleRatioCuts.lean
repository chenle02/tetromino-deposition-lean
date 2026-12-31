/-
Le Chen. Deterministic path decomposition across grid cuts and the two-case contradiction.
Uses cut_max attainment, winner/score_le for height and prefix flow, and passage_chain to
produce intermediate sites and weightsAt rewards on each subinterval. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioArith
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Cell.Tilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

/-- Split a realized non-bottom passage into `K + 1` consecutive attaining subintervals. -/
lemma passage_chain {n : Counts} {b : Marks} (hn : good n) (K : ℕ) :
    ∀ (rt : ℕ → Time) (x0 y : ℤ) (qtot : ℤ),
    (∀ j, j < K + 1 → rt j ≤ rt (j + 1)) →
    passage n b (rt 0) (rt (K + 1)) x0 y = ↑qtot →
    ∃ xs qs : ℕ → ℤ, xs 0 = x0 ∧ xs (K + 1) = y ∧
      (∀ j, j < K + 1 → qs j ∈ weightsAt n b (rt j) (rt (j + 1)) (xs j) (xs (j + 1))) ∧
      qtot = ∑ j ∈ Finset.range (K + 1), qs j := by
  induction K with
  | zero =>
    intro rt x0 y qtot hstep hp
    have hst : rt 0 ≤ rt (0 + 1) := hstep 0 (by omega)
    have hmem : qtot ∈ weightsAt n b (rt 0) (rt (0 + 1)) x0 y :=
      ((passage_coe hn hst).mp hp).1
    refine ⟨fun j => if j = 0 then x0 else y, fun _ => qtot, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hmem
    · simp
  | succ K ih =>
    intro rt x0 y qtot hstep hp
    have hmono : ∀ (a c : ℕ), a ≤ c → c ≤ K + 1 + 1 → rt a ≤ rt c := by
      intro a c
      induction c with
      | zero =>
        intro hac _
        have ha : a = 0 := by omega
        subst ha
        exact le_rfl
      | succ c ih_c =>
        intro hac hcK
        by_cases h : a = c + 1
        · subst h
          exact le_rfl
        · have hac' : a ≤ c := by omega
          exact le_trans (ih_c hac' (by omega)) (hstep c (by omega))
    have hsr : rt 0 ≤ rt (K + 1) := hmono 0 (K + 1) (by omega) (by omega)
    have hrt : rt (K + 1) ≤ rt (K + 1 + 1) := hmono (K + 1) (K + 1 + 1) (by omega) (by omega)
    have hcut := cut_max (n := n) (b := b) (s := rt 0) (r := rt (K + 1))
      (t := rt (K + 1 + 1)) (x := x0) (y := y) hn hsr hrt
    obtain ⟨zL, hzL⟩ := hcut.1
    change passage n b (rt 0) (rt (K + 1)) x0 zL +
      passage n b (rt (K + 1)) (rt (K + 1 + 1)) zL y =
      passage n b (rt 0) (rt (K + 1 + 1)) x0 y at hzL
    rw [hp] at hzL
    have hLne : passage n b (rt 0) (rt (K + 1)) x0 zL ≠ ⊥ := by
      intro hL
      rw [hL] at hzL
      simp at hzL
    have hRne : passage n b (rt (K + 1)) (rt (K + 1 + 1)) zL y ≠ ⊥ := by
      intro hR
      rw [hR] at hzL
      simp at hzL
    obtain ⟨qL, hLeq, _⟩ := optimal_weight (n := n) (b := b) (s := rt 0)
      (t := rt (K + 1)) (x := x0) (y := zL) hn hsr hLne
    obtain ⟨qR, hReq, hqR⟩ := optimal_weight (n := n) (b := b) (s := rt (K + 1))
      (t := rt (K + 1 + 1)) (x := zL) (y := y) hn hrt hRne
    obtain ⟨xs', qs', hxs0, hxsK, hqs', hsumL⟩ :=
      ih rt x0 zL qL (by intro j hj; exact hstep j (by omega)) hLeq
    have hsumZ : qL + qR = qtot := by
      rw [hLeq, hReq] at hzL
      rw [← WithBot.coe_add, WithBot.coe_inj] at hzL
      exact hzL
    refine ⟨fun j => if j = K + 1 + 1 then y else xs' j,
      fun j => if j = K + 1 then qR else qs' j, ?_, ?_, ?_, ?_⟩
    · simpa using hxs0
    · simp
    · intro j hj
      by_cases hjeq : j = K + 1
      · subst hjeq
        simpa [hxsK] using hqR
      · have hlt : j < K + 1 := by omega
        have hmem := hqs' j hlt
        have h1 : (if j = K + 1 + 1 then y else xs' j) = xs' j :=
          ite_eq_right (by omega)
        have h2 : (if j + 1 = K + 1 + 1 then y else xs' (j + 1)) = xs' (j + 1) :=
          ite_eq_right (by omega)
        simpa only [ite_eq_right hjeq, h1, h2] using hmem
    · rw [Finset.sum_range_succ]
      have hsum_eq : ∑ j ∈ Finset.range (K + 1),
          (if j = K + 1 then qR else qs' j) = ∑ j ∈ Finset.range (K + 1), qs' j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjne : j ≠ K + 1 := by
          have := Finset.mem_range.mp hj
          omega
        exact ite_eq_right hjne
      rw [hsum_eq, ite_eq_left rfl]
      omega

lemma gridStep_time_diff (u t : Time) (m j : ℕ) :
    ((gridTime u t (m + (j + 1)) : Time) : ℝ) -
      ((gridTime u t (m + j) : Time) : ℝ) = (t : ℝ) := by
  rw [gridTime_real, gridTime_real]
  push_cast
  ring

/-- Deterministic contradiction on one record when all four bounds hold at the chosen group. -/
lemma group_path_false {n : Counts} {bm : Bits} (hn : good n)
    (vr Bs δ η A Mp MpP Ms ML eps : ℝ) (u t T : Time) (K i : ℕ)
    (ht : 0 ≤ (t : ℝ)) (hB : 0 < Bs) (_hδ : 0 < δ) (_hη : 0 < η)
    (heps0 : 0 ≤ eps) (hepsη : eps ≤ η) (heps4 : eps ≤ 1 / 4)
    (hcpos : 0 < 1 / 4 - 2 * eps) (hK1 : 1 ≤ K)
    (hKcond : MpP + Ms - (K : ℝ) * δ < -ML)
    (hAcond : MpP + Ms + (K : ℝ) * Mp - (1 / 4 - 2 * eps) * A < -ML)
    (hTop : gridTime u t (i * K + K) ≤ T)
    (hpref : ∀ y : ℤ, flow realStep n (marks bm) 0 (fun _ => 0) (gridTime u t (i * K)) y ≤
      ((gridTime u t (i * K) : Time) : ℝ) * vr + MpP * Bs + eps * |(y : ℝ)| / Bs)
    (hlow : -(ML * Bs) ≤ height n bm T 0 0 - (T : ℝ) * vr)
    (hsuf : suffixPenaltyBound n (marks bm) vr Bs Ms T)
    (hblk : ∀ j, j < K →
      shortfallWinBound n (marks bm) vr Bs δ η
        (gridTime u t (i * K + j)) (gridTime u t (i * K + (j + 1))) A ∧
      upperPathBound n (marks bm) vr Bs Mp eps (K : ℝ)
        (gridTime u t (i * K + j)) (gridTime u t (i * K + (j + 1)))) : False := by
  classical
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, K = k0 + 1 := ⟨K - 1, by omega⟩
  subst hk0
  have h0lo : (0 : Time) ≤ gridTime u t (i * (k0 + 1)) := bot_le
  have hlo_hi : gridTime u t (i * (k0 + 1)) ≤ gridTime u t (i * (k0 + 1) + (k0 + 1)) :=
    gridTime_le ht (by omega)
  have h0_hi : (0 : Time) ≤ gridTime u t (i * (k0 + 1) + (k0 + 1)) := h0lo.trans hlo_hi
  have h0T : (0 : Time) ≤ T := h0_hi.trans hTop
  obtain ⟨xS, qtot, hptot, hfltot⟩ :=
    winner (n := n) (s := (0 : Time)) (t := T) hn h0T (marks bm) (fun _ => 0) 0
  have hfltot' : flow realStep n (marks bm) 0 (fun _ => 0) T 0 = (qtot : ℝ) := by
    simpa using hfltot
  have hheight : height n bm T 0 0 = (qtot : ℝ) := hfltot'
  rw [hheight] at hlow
  have hcut2 := cut_max (n := n) (b := marks bm) (s := (0 : Time))
    (r := gridTime u t (i * (k0 + 1) + (k0 + 1))) (t := T) (x := xS) (y := (0 : ℤ)) hn h0_hi hTop
  obtain ⟨z2, hz2⟩ := hcut2.1
  change passage n (marks bm) 0 (gridTime u t (i * (k0 + 1) + (k0 + 1))) xS z2 +
    passage n (marks bm) (gridTime u t (i * (k0 + 1) + (k0 + 1))) T z2 0 =
    passage n (marks bm) 0 T xS 0 at hz2
  rw [hptot] at hz2
  have hcut1 := cut_max (n := n) (b := marks bm) (s := (0 : Time))
    (r := gridTime u t (i * (k0 + 1)))
    (t := gridTime u t (i * (k0 + 1) + (k0 + 1))) (x := xS) (y := z2) hn h0lo hlo_hi
  obtain ⟨z1, hz1⟩ := hcut1.1
  change passage n (marks bm) 0 (gridTime u t (i * (k0 + 1))) xS z1 +
    passage n (marks bm) (gridTime u t (i * (k0 + 1)))
      (gridTime u t (i * (k0 + 1) + (k0 + 1))) z1 z2 =
    passage n (marks bm) 0 (gridTime u t (i * (k0 + 1) + (k0 + 1))) xS z2 at hz1
  rw [← hz1] at hz2
  have hAGne : passage n (marks bm) 0 (gridTime u t (i * (k0 + 1))) xS z1 +
      passage n (marks bm) (gridTime u t (i * (k0 + 1)))
        (gridTime u t (i * (k0 + 1) + (k0 + 1))) z1 z2 ≠ ⊥ := by
    intro h
    rw [h] at hz2
    simp at hz2
  have hSne : passage n (marks bm) (gridTime u t (i * (k0 + 1) + (k0 + 1))) T z2 0 ≠ ⊥ := by
    intro h
    rw [h] at hz2
    simp at hz2
  have hAne : passage n (marks bm) 0 (gridTime u t (i * (k0 + 1))) xS z1 ≠ ⊥ := by
    intro h
    rw [h] at hAGne
    simp at hAGne
  have hGne : passage n (marks bm) (gridTime u t (i * (k0 + 1)))
      (gridTime u t (i * (k0 + 1) + (k0 + 1))) z1 z2 ≠ ⊥ := by
    intro h
    rw [h] at hAGne
    simp at hAGne
  obtain ⟨qpre, hpre_eq, _⟩ := optimal_weight (n := n) (b := marks bm)
    (s := (0 : Time)) (t := gridTime u t (i * (k0 + 1))) (x := xS) (y := z1) hn h0lo hAne
  obtain ⟨qG, hG_eq, _⟩ := optimal_weight (n := n) (b := marks bm)
    (s := gridTime u t (i * (k0 + 1)))
    (t := gridTime u t (i * (k0 + 1) + (k0 + 1))) (x := z1) (y := z2) hn hlo_hi hGne
  obtain ⟨qsuf, hsuf_eq, hqsuf⟩ := optimal_weight (n := n) (b := marks bm)
    (s := gridTime u t (i * (k0 + 1) + (k0 + 1))) (t := T) (x := z2) (y := (0 : ℤ)) hn hTop hSne
  have hstepG : ∀ j, j < k0 + 1 →
      gridTime u t (i * (k0 + 1) + j) ≤ gridTime u t (i * (k0 + 1) + (j + 1)) :=
    fun j _ => gridTime_le ht (by omega)
  have hG_eq' : passage n (marks bm)
      ((fun j => gridTime u t (i * (k0 + 1) + j)) 0)
      ((fun j => gridTime u t (i * (k0 + 1) + j)) (k0 + 1)) z1 z2 = ↑qG := by
    exact hG_eq
  obtain ⟨xs, qs, hxs0, hxsK, hqs_mem, hQsumZ⟩ :=
    passage_chain hn k0 (fun j => gridTime u t (i * (k0 + 1) + j)) z1 z2 qG hstepG hG_eq'
  have hz2' := hz2
  rw [hpre_eq, hG_eq, hsuf_eq] at hz2'
  have hInt : (qpre + qG) + qsuf = qtot := by
    rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at hz2'
    exact hz2'
  have hQtot : (qtot : ℝ) = (qpre : ℝ) + (∑ j ∈ Finset.range (k0 + 1), (qs j : ℝ)) + (qsuf : ℝ) := by
    have hGcast : (qG : ℝ) = ∑ j ∈ Finset.range (k0 + 1), (qs j : ℝ) := by
      exact_mod_cast hQsumZ
    have hcast : (qtot : ℝ) = ((qpre : ℝ) + (qG : ℝ)) + (qsuf : ℝ) := by
      exact_mod_cast hInt.symm
    linarith
  have hsc_pre := score_le (n := n) (b := marks bm) (s := (0 : Time))
    (t := gridTime u t (i * (k0 + 1))) hn h0lo (fun _ => 0) hpre_eq
  have hsc_pre' : (qpre : ℝ) ≤
      flow realStep n (marks bm) 0 (fun _ => 0) (gridTime u t (i * (k0 + 1))) z1 := by
    simpa using hsc_pre
  have hpre_b : (qpre : ℝ) ≤ ((gridTime u t (i * (k0 + 1)) : Time) : ℝ) * vr +
      MpP * Bs + eps * |(xs 0 : ℝ)| / Bs := by
    rw [hxs0]
    linarith [hsc_pre', hpref z1]
  have hsuf_b : (qsuf : ℝ) - ((T : ℝ) - ((gridTime u t (i * (k0 + 1) + (k0 + 1)) : Time) : ℝ)) * vr ≤
      Ms * Bs - |(xs (k0 + 1) : ℝ)| / (4 * Bs) := by
    have h := hsuf (gridTime u t (i * (k0 + 1) + (k0 + 1))) hTop z2 qsuf hqsuf
    rw [← hxsK] at h
    exact h
  have hgap : ((gridTime u t (i * (k0 + 1) + (k0 + 1)) : Time) : ℝ) -
      ((gridTime u t (i * (k0 + 1)) : Time) : ℝ) = ((k0 + 1 : ℕ) : ℝ) * (t : ℝ) := by
    rw [gridTime_real, gridTime_real]
    push_cast
    ring
  have hgapv : ((gridTime u t (i * (k0 + 1) + (k0 + 1)) : Time) : ℝ) * vr -
      ((gridTime u t (i * (k0 + 1)) : Time) : ℝ) * vr =
      ((k0 + 1 : ℕ) : ℝ) * (t : ℝ) * vr := by
    have h := congrArg (fun r : ℝ => r * vr) hgap
    convert h using 1
    ring
  have hD0 : 0 ≤ (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|) := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have haux : ∀ (d m : ℕ), |(xs m : ℝ)| ≤ |(xs (m + d) : ℝ)| +
      (∑ j ∈ Finset.range d, |(xs (m + j) : ℝ) - (xs (m + j + 1) : ℝ)|) := by
    intro d
    induction d with
    | zero => intro m; simp
    | succ d ih =>
      intro m
      have hprev := ih m
      have htri : |(xs (m + d) : ℝ)| ≤ |(xs (m + d + 1) : ℝ)| +
          |(xs (m + d) : ℝ) - (xs (m + d + 1) : ℝ)| := by
        have habs := abs_add_le ((xs (m + d) : ℝ) - (xs (m + d + 1) : ℝ)) ((xs (m + d + 1) : ℝ))
        have heq : ((xs (m + d) : ℝ) - (xs (m + d + 1) : ℝ)) + (xs (m + d + 1) : ℝ) =
            (xs (m + d) : ℝ) := by ring
        rw [heq] at habs
        linarith
      rw [Finset.sum_range_succ]
      have heq2 : m + (d + 1) = m + d + 1 := by omega
      rw [heq2]
      linarith
  have habs_le : ∀ m, m ≤ k0 + 1 →
      |(xs m : ℝ)| ≤ |(xs (k0 + 1) : ℝ)| + (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|) := by
    intro m hm
    have h1 := haux (k0 + 1 - m) m
    have hmk : m + (k0 + 1 - m) = k0 + 1 := by omega
    rw [hmk] at h1
    have hsub : (∑ j ∈ Finset.range (k0 + 1 - m),
        |(xs (m + j) : ℝ) - (xs (m + j + 1) : ℝ)|) ≤
        ∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)| := by
      calc (∑ j ∈ Finset.range (k0 + 1 - m),
          |(xs (m + j) : ℝ) - (xs (m + j + 1) : ℝ)|)
          = ∑ j ∈ Finset.Ico m (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)| := by
            exact (Finset.sum_Ico_eq_sum_range
              (fun j : ℕ => |(xs j : ℝ) - (xs (j + 1) : ℝ)|) m (k0 + 1)).symm
        _ ≤ ∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
          · intro j _ _
            exact abs_nonneg _
    linarith
  have hx0D := habs_le 0 (Nat.zero_le _)
  by_cases hout : ∃ j ∈ Finset.range (k0 + 1), A * Bs ^ 2 < |(xs (j + 1) : ℝ)|
  · obtain ⟨j0, hj0, hjout⟩ := hout
    have hj0lt : j0 < k0 + 1 := Finset.mem_range.mp hj0
    have hZgt : A * Bs ^ 2 < |(xs (k0 + 1) : ℝ)| + (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|) := by
      have := habs_le (j0 + 1) (by omega)
      linarith
    have hup_each : ∀ j ∈ Finset.range (k0 + 1),
        ((qs j : ℝ) - (t : ℝ) * vr) ≤
          Mp * Bs + eps * |(xs (j + 1) : ℝ)| / (((k0 + 1 : ℕ) : ℝ) * Bs) -
            |(xs j : ℝ) - (xs (j + 1) : ℝ)| / (2 * Bs) := by
      intro j hj
      have hjlt : j < k0 + 1 := Finset.mem_range.mp hj
      have hu := (hblk j hjlt).2 (xs j) (xs (j + 1)) (qs j) (hqs_mem j hjlt)
      rw [gridStep_time_diff] at hu
      exact hu
    have hsumU := Finset.sum_le_sum hup_each
    have hL2 : ∑ j ∈ Finset.range (k0 + 1), ((qs j : ℝ) - (t : ℝ) * vr) =
        (∑ j ∈ Finset.range (k0 + 1), (qs j : ℝ)) - ((k0 + 1 : ℕ) : ℝ) * ((t : ℝ) * vr) := by
      have hsub : ∑ j ∈ Finset.range (k0 + 1), ((qs j : ℝ) - (t : ℝ) * vr) =
          (∑ j ∈ Finset.range (k0 + 1), (qs j : ℝ)) -
            ∑ _j ∈ Finset.range (k0 + 1), ((t : ℝ) * vr) := Finset.sum_sub_distrib _ _
      have hc : ∑ _j ∈ Finset.range (k0 + 1), ((t : ℝ) * vr) =
          ((k0 + 1 : ℕ) : ℝ) * ((t : ℝ) * vr) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsub, hc]
    have hR2 : ∑ j ∈ Finset.range (k0 + 1),
        (Mp * Bs + eps * |(xs (j + 1) : ℝ)| / (((k0 + 1 : ℕ) : ℝ) * Bs) -
          |(xs j : ℝ) - (xs (j + 1) : ℝ)| / (2 * Bs)) =
        (((k0 + 1 : ℕ) : ℝ) * (Mp * Bs)) +
          eps * (∑ j ∈ Finset.range (k0 + 1), |(xs (j + 1) : ℝ)|) / (((k0 + 1 : ℕ) : ℝ) * Bs) - (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|) / (2 * Bs) := by
      have hsub := Finset.sum_sub_distrib
        (s := Finset.range (k0 + 1))
        (f := fun j => Mp * Bs + eps * |(xs (j + 1) : ℝ)| / (((k0 + 1 : ℕ) : ℝ) * Bs))
        (g := fun j => |(xs j : ℝ) - (xs (j + 1) : ℝ)| / (2 * Bs))
      have hadd := Finset.sum_add_distrib
        (s := Finset.range (k0 + 1))
        (f := fun _ => Mp * Bs)
        (g := fun j => eps * |(xs (j + 1) : ℝ)| / (((k0 + 1 : ℕ) : ℝ) * Bs))
      have hc : ∑ _j ∈ Finset.range (k0 + 1), (Mp * Bs) = ((k0 + 1 : ℕ) : ℝ) * (Mp * Bs) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have htermY : ∑ j ∈ Finset.range (k0 + 1),
          eps * |(xs (j + 1) : ℝ)| / (((k0 + 1 : ℕ) : ℝ) * Bs) =
          eps * (∑ j ∈ Finset.range (k0 + 1), |(xs (j + 1) : ℝ)|) / (((k0 + 1 : ℕ) : ℝ) * Bs) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      have htermD : ∑ j ∈ Finset.range (k0 + 1),
          |(xs j : ℝ) - (xs (j + 1) : ℝ)| / (2 * Bs) = (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|) / (2 * Bs) := by
        rw [← Finset.sum_div]
      rw [hsub, hadd, hc, htermY, htermD]
    rw [hL2, hR2] at hsumU
    have hYsum : (∑ j ∈ Finset.range (k0 + 1), |(xs (j + 1) : ℝ)|) ≤ ((k0 + 1 : ℕ) : ℝ) * (|(xs (k0 + 1) : ℝ)| + (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|)) := by
      have hsumY := Finset.sum_le_sum (s := Finset.range (k0 + 1))
        (f := fun j => |(xs (j + 1) : ℝ)|)
        (g := fun _ => |(xs (k0 + 1) : ℝ)| + (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|))
        (fun j hj => habs_le (j + 1) (by have := Finset.mem_range.mp hj; omega))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsumY
      exact hsumY
    have hkRpos : (0 : ℝ) < ((k0 + 1 : ℕ) : ℝ) := by
      have : 0 < k0 + 1 := by omega
      exact_mod_cast this
    exact case2_false (B := Bs) (ML := ML) (eps := eps) (Mp := Mp) (MpP := MpP) (Ms := Ms)
      (kR := ((k0 + 1 : ℕ) : ℝ)) (A := A) (Y := (∑ j ∈ Finset.range (k0 + 1), |(xs (j + 1) : ℝ)|))
      (Z := |(xs (k0 + 1) : ℝ)| + (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|)) (D := (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|))
      (absxK := |(xs (k0 + 1) : ℝ)|) (absx0 := |(xs 0 : ℝ)|)
      (X0 := (qtot : ℝ) - (T : ℝ) * vr)
      hB hkRpos heps0 hcpos hD0 rfl hZgt hYsum hx0D
      hlow (by nlinarith [hpre_b, hsumU, hsuf_b, hQtot, hgapv]) hAcond
  · have hinside : ∀ j ∈ Finset.range (k0 + 1), |(xs (j + 1) : ℝ)| ≤ A * Bs ^ 2 := by
      intro j hj
      apply le_of_not_gt
      intro hgt
      exact hout ⟨j, hj, hgt⟩
    have hshort_each : ∀ j ∈ Finset.range (k0 + 1),
        ((qs j : ℝ) - (t : ℝ) * vr + η * |(xs j : ℝ) - (xs (j + 1) : ℝ)| / Bs) ≤ -δ * Bs := by
      intro j hj
      have hjlt : j < k0 + 1 := Finset.mem_range.mp hj
      have hs := (hblk j hjlt).1 (xs j) (xs (j + 1)) (qs j) (hinside j hj) (hqs_mem j hjlt)
      rw [gridStep_time_diff] at hs
      exact hs
    have hsumS := Finset.sum_le_sum hshort_each
    have hL1 : ∑ j ∈ Finset.range (k0 + 1),
        ((qs j : ℝ) - (t : ℝ) * vr + η * |(xs j : ℝ) - (xs (j + 1) : ℝ)| / Bs) =
        (∑ j ∈ Finset.range (k0 + 1), (qs j : ℝ)) - ((k0 + 1 : ℕ) : ℝ) * ((t : ℝ) * vr) +
          η * (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|) / Bs := by
      have hadd : ∑ j ∈ Finset.range (k0 + 1),
          ((qs j : ℝ) - (t : ℝ) * vr + η * |(xs j : ℝ) - (xs (j + 1) : ℝ)| / Bs) =
          (∑ j ∈ Finset.range (k0 + 1), ((qs j : ℝ) - (t : ℝ) * vr)) +
            ∑ j ∈ Finset.range (k0 + 1), (η * |(xs j : ℝ) - (xs (j + 1) : ℝ)| / Bs) :=
        Finset.sum_add_distrib
      have hsub : ∑ j ∈ Finset.range (k0 + 1), ((qs j : ℝ) - (t : ℝ) * vr) =
          (∑ j ∈ Finset.range (k0 + 1), (qs j : ℝ)) -
            ∑ _j ∈ Finset.range (k0 + 1), ((t : ℝ) * vr) := Finset.sum_sub_distrib _ _
      have hc : ∑ _j ∈ Finset.range (k0 + 1), ((t : ℝ) * vr) =
          ((k0 + 1 : ℕ) : ℝ) * ((t : ℝ) * vr) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hterm : ∑ j ∈ Finset.range (k0 + 1), (η * |(xs j : ℝ) - (xs (j + 1) : ℝ)| / Bs) =
          η * (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|) / Bs := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      rw [hadd, hsub, hc, hterm]
    have hR1 : ∑ _j ∈ Finset.range (k0 + 1), (-δ * Bs) =
        -(((k0 + 1 : ℕ) : ℝ) * δ * Bs) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hL1, hR1] at hsumS
    have hlow' : -(ML * Bs) ≤ (qtot : ℝ) - (T : ℝ) * vr := hlow
    have hup' : (qtot : ℝ) - (T : ℝ) * vr ≤
        (MpP + Ms) * Bs - ((k0 + 1 : ℕ) : ℝ) * δ * Bs +
          eps * |(xs 0 : ℝ)| / Bs - η * (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|) / Bs -
          |(xs (k0 + 1) : ℝ)| / (4 * Bs) := by
      nlinarith [hpre_b, hsumS, hsuf_b, hQtot, hgapv]
    exact case1_false (B := Bs) (ML := ML) (δ := δ) (η := η) (eps := eps)
      (MpP := MpP) (Ms := Ms) (kR := ((k0 + 1 : ℕ) : ℝ)) (D := (∑ j ∈ Finset.range (k0 + 1), |(xs j : ℝ) - (xs (j + 1) : ℝ)|))
      (absx0 := |(xs 0 : ℝ)|) (absxK := |(xs (k0 + 1) : ℝ)|)
      (X0 := (qtot : ℝ) - (T : ℝ) * vr)
      hB heps0 hepsη heps4 hD0 (abs_nonneg _) hx0D hlow' hup' hKcond

end PhysicalScaleRatio

end TetrominoDeposition.Cell
