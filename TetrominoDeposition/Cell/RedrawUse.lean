/-
Le Chen. The redraw used for the rough contacts, from the statement `RedrawCost` of the redraw
(Cell/RedrawTarget.lean). For each counted site i the list has the entries k = 3l + (e+1): the test
at the site i + e and the radius 2^l, active when c₀h ≤ 2^l. The bounds are then summed over i.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RedrawTarget
public import TetrominoDeposition.Cell.RoughContactsRedraw

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Competition

universe u

namespace Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {s t : Time}

/-- The counted event of the redraw is the event `Counted` of the count. -/
lemma counted_prob (h : MarkedClocks α P N M) (hst : s ≤ t) (y : ℤ) (hy : 1 ≤ y) (a i : ℤ)
    (c : ℝ) : P (Redraw.counted N M t s y a i c) =
      ∫⁻ ω, eventInd (Counted i c) N M t y a s ω ∂P := by
  rw [event_prob (counted_local i c) h hst y hy a]
  refine measure_congr ?_
  filter_upwards [search_event h.1] with ω hω
  have hb := joint_best hω.1 hst (marks (M ω)) y a
  change (_ ∧ _) ↔ (Near _ _ _ c ∧ _)
  rw [near_contact hω.1 hst, worth_eq hb]
  rfl

end Competition

lemma two_rpow_level (l : ℕ) (x : ℝ) : ((2:ℝ)^l)^x = (2:ℝ)^((l:ℝ) * x) := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- `RedrawAtTime` from the cost of a failure. -/
theorem redrawAtTime_of_cost (α : unitInterval) (H : RedrawCost.{u} α) : RedrawAtTime.{u} α := by
  classical
  intro om h0 h1 c₀ C₀ c₁ hc₀ hC₀ hc₁
  let K : ℝ := max 256 (max C₀ 3)
  have hK256 : (256:ℝ) ≤ K := le_max_left _ _
  have hKC : C₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : (3:ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨A, D, c', hA, hD, -, hc', HR⟩ := H om h0 h1 c₀ K c₁ hc₀ (by linarith) hc₁
  refine ⟨max A D, c', by positivity, hc', ?_⟩
  intro s t hs hst n hn a h hh T hT0 hTloc Ω _ P _ N M hm hprob
  have hny : (1:ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℕ, c₀ * h ≤ (2:ℝ)^L0 :=
    (pow_unbounded_of_one_lt (c₀ * h) (by norm_num : (1:ℝ) < 2)).imp fun _ => le_of_lt
  let z : ℕ → ℤ := fun k => ((k % 3 : ℕ) : ℤ) - 1
  let lev : ℕ → ℕ := fun k => if c₀ * h ≤ (2:ℝ)^(k/3) then k/3 else L0
  let G : ℕ → Set ClockField := fun k => if c₀ * h ≤ (2:ℝ)^(k/3) then univ else ∅
  -- the bound at one site
  have site : ∀ i : ℤ, P {ω | Contact (N ω) (marks (M ω)) t s n a h ∧
      ((best (N ω) (marks (M ω)) t n a - h : ℝ) : WithBot ℝ) ≤
        total (N ω) (marks (M ω)) t s n a i ∧
      ∃ j, |j - i| ≤ 1 ∧ ∃ l, fieldOf (N ω) (M ω) ∈ T j l} ≤
      ENNReal.ofReal A * ∑' l : ℕ, (if c₀ * h ≤ (2:ℝ)^l then
        ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-om)))) *
          P (Redraw.counted N M t s n a i (D * 2^l)) else 0) := by
    intro i
    let F : ℕ → Set ClockField := fun k => T (i + z k) (k/3)
    have hlist : Redraw.TestList P N M s i om c₀ K c₁ h lev (fun _ => 0) z G F := by
      refine ⟨fun k => ?_, fun x j => ?_⟩
      · by_cases hk : c₀ * h ≤ (2:ℝ)^(k/3)
        · have hl : lev k = k/3 := ite_eq_left hk
          refine ⟨by rw [hl]; exact hk, by simp only [G, ite_eq_left hk]; exact MeasurableSet.univ,
            ?_, ?_⟩
          · rw [hl]
            refine BondTest.isLocal_mono (hTloc (i + z k) (k/3)) fun p v hv => ?_
            refine ⟨hv.1.trans (mul_le_mul_of_nonneg_right hK256 (by positivity)), ?_, ?_⟩
            · have hL : (2:Time)^(k/3) ≤ (K * (2:ℝ)^(k/3)).toNNReal := by
                rw [Real.le_toNNReal_iff_coe_le (by positivity)]
                push_cast
                nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) (k/3)]
              simp only [tsub_zero]
              exact lt_of_le_of_lt (tsub_le_tsub_left hL s) hv.2.1
            · simp only [tsub_zero]; exact hv.2.2
          · rw [hl, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := hprob (i + z k) (k/3)
            rw [two_rpow_level] at this
            exact this.trans (mul_le_mul_of_nonneg_right hKC (Real.exp_pos _).le)
        · have hl : lev k = L0 := ite_eq_right hk
          have hF : F k = ∅ := hT0 _ _ (not_le.mp hk)
          refine ⟨by rw [hl]; exact hL0, by simp only [G, ite_eq_right hk]; exact MeasurableSet.empty,
            by rw [hF]; exact BondTest.isLocal_empty, ?_⟩
          rw [hF]; simp
      · have hsub : {k | lev k = j ∧ x ∈ G k} ⊆ ((Finset.Icc (3*j) (3*j+2) : Finset ℕ) : Set ℕ) := by
          rintro k ⟨hk1, hk2⟩
          by_cases hk : c₀ * h ≤ (2:ℝ)^(k/3)
          · have hl : k/3 = j := by rw [← hk1]; exact (ite_eq_left hk).symm
            rw [Finset.coe_Icc, mem_Icc]; omega
          · simp only [G, ite_eq_right hk] at hk2; exact hk2.elim
        refine (encard_mono hsub).trans ?_
        rw [encard_coe_eq_coe_finsetCard, Nat.card_Icc]
        have h3 : (3:ℝ) ≤ K * (1 + (2:ℝ)^j)^K := by
          have : (1:ℝ) ≤ (1 + (2:ℝ)^j)^K :=
            Real.one_le_rpow (by linarith [pow_pos (show (0:ℝ) < 2 by norm_num) j]) (by linarith)
          nlinarith
        have : 3 ≤ ⌈K * (1 + (2:ℝ)^j)^K⌉₊ := by exact_mod_cast h3.trans (Nat.le_ceil _)
        exact_mod_cast (show 3*j+2+1-3*j = 3 by omega) ▸ this
    have hb := HR Ω P N M hm t s hs hst n hn a i h hh lev (fun _ => 0) z G F hlist univ
      MeasurableSet.univ
    refine (measure_mono ?_).trans (hb.trans ?_)
    · rintro ω ⟨hC, hin, j, hj, l, hl⟩
      refine ⟨⟨mem_univ _, hC, hin⟩, ?_⟩
      have hji : j - i = -1 ∨ j - i = 0 ∨ j - i = 1 := by
        have := abs_le.mp hj; omega
      obtain ⟨r, hr3, hr⟩ : ∃ r : ℕ, r < 3 ∧ ((r:ℤ) - 1) = j - i := by
        rcases hji with h | h | h
        · exact ⟨0, by norm_num, by rw [h]; norm_num⟩
        · exact ⟨1, by norm_num, by rw [h]; norm_num⟩
        · exact ⟨2, by norm_num, by rw [h]; norm_num⟩
      have hdiv : (3*l + r)/3 = l := by omega
      have hmod : (3*l + r) % 3 = r := by omega
      have hact : c₀ * h ≤ (2:ℝ)^l := by
        by_contra hno
        rw [hT0 j l (not_le.mp hno)] at hl
        exact hl
      refine ⟨3*l + r, ?_, ?_⟩
      · simp only [G, hdiv, ite_eq_left hact]; exact mem_univ _
      · change fieldOf (N ω) (M ω) ∈ T (i + (((3*l + r) % 3 : ℕ) - 1)) ((3*l + r)/3)
        rw [hdiv, hmod, hr]
        convert hl using 2; ring
    · refine mul_le_mul' le_rfl (tsum_le_tsum fun l => ?_)
      split_ifs
      · exact mul_le_mul' le_rfl (measure_mono inter_subset_right)
      · exact le_rfl
  -- the sum over the sites
  refine (tsum_le_tsum site).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l => ?_
  by_cases hl : c₀ * h ≤ (2:ℝ)^l
  · simp only [ite_eq_left hl]
    rw [ENNReal.tsum_mul_left, ← mul_assoc]
    have hsum : ∑' i : ℤ, P (Redraw.counted N M t s n a i (D * 2^l)) =
        countAt P N M t n a (D * 2^l) s := by
      rw [count_sum hm hst n hny a]
      exact tsum_congr fun i => counted_prob hm hst n hny a i _
    rw [hsum]
    refine mul_le_mul' ?_ (countAt_mono hm hst n a
      (mul_le_mul_of_nonneg_right (le_max_right A D) (by positivity)))
    rw [← ENNReal.ofReal_mul (by linarith), two_rpow_level, neg_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left A D)
      (Real.exp_pos _).le)
  · simp only [ite_eq_right hl, tsum_zero, mul_zero, le_refl]

/-- The `RoughContacts` from the bond tests and the cost of a failure. -/
theorem roughContacts_of_cost (α : unitInterval) (hB : BondTests.{u} α)
    (H : RedrawCost.{u} α) : RoughContacts.{u} α :=
  roughContacts_of_redraw α hB (redrawAtTime_of_cost α H)

end TetrominoDeposition.Cell
