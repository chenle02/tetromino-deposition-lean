/-
Le Chen. Product bounds over L disjoint groups of length-t subintervals and choice of L making
the no-good-group probability at most 1/10. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioGroupProb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval}
  {N : Ω → Counts} {M : Ω → Bits}

lemma family_group_product_eq [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    (E : ℕ → Set Ω) (u t : Time) (K : ℕ) (ht : 0 ≤ (t : ℝ))
    (hstop : ∀ i : ℕ, RecProx P (preStopped N M (gridTime u t ((i + 1) * K))) (E i))
    (hres : ∀ (i : ℕ) (c s_off : Time), c + s_off = gridTime u t (i * K) →
      RecProx P (preResume N M c) (E i)) (L : ℕ) :
    P.real (⋂ i ∈ Finset.range L, E i) = ∏ i ∈ Finset.range L, P.real (E i) := by
  apply measureReal_prod_of_interval_prox hM E
    (fun i => gridTime u t (i * K)) (fun i => gridTime u t ((i + 1) * K)) _ hstop _ L
  · intro i j hij
    apply gridTime_le ht
    exact Nat.mul_le_mul (by omega) (le_refl K)
  · intro i c s_off hcs
    exact hres i c s_off hcs

lemma no_group_prob_le [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K L : ℕ) (ht : 0 ≤ (t : ℝ))
    {p : ℝ} (hgroup : ∀ i : ℕ, (p / 2) ^ K ≤
      P.real (groupGoodEv N M vr B δ η A Mp eps k t u K i)) :
    P.real (⋂ i ∈ Finset.range L,
        (groupGoodEv N M vr B δ η A Mp eps k t u K i)ᶜ) ≤
      (1 - (p / 2) ^ K) ^ L := by
  have hprod := family_group_product_eq hM
    (fun i : ℕ => (groupGoodEv N M vr B δ η A Mp eps k t u K i)ᶜ) u t K ht
    (fun i => (groupGoodEv_stoppedProx hM vr B δ η A Mp eps k t u K ht i
      (gridTime u t ((i + 1) * K)) le_rfl).compl)
    (fun i c s_off hcs => (groupGoodEv_resumeProx hM vr B δ η A Mp eps k t u K i c s_off hcs).compl) L
  have hterm : ∀ i ∈ Finset.range L,
      P.real ((groupGoodEv N M vr B δ η A Mp eps k t u K i)ᶜ) ≤ 1 - (p / 2) ^ K := by
    intro i hi
    have hgm := groupGoodEv_measurable (N := N) (M := M) vr B δ η A Mp eps k t u K hM i
    have hsum := measureReal_add_measureReal_compl₀ (μ := P) hgm.nullMeasurableSet
    have hu : P.real (Set.univ : Set Ω) = 1 := by simp
    rw [hu] at hsum
    have hg := hgroup i
    linarith
  have hP := Finset.prod_le_prod₀ (s := Finset.range L)
    (f := fun i => P.real ((groupGoodEv N M vr B δ η A Mp eps k t u K i)ᶜ))
    (g := fun _ : ℕ => 1 - (p / 2) ^ K)
    (by intro i _; exact (measureReal_nonneg : (0 : ℝ) ≤ P.real ((groupGoodEv N M vr B δ η A Mp eps k t u K i)ᶜ))) hterm
  rw [hprod]
  simpa only [Finset.prod_const, Finset.card_range] using hP

lemma exists_L_no_group [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K : ℕ) (ht : 0 ≤ (t : ℝ))
    {p : ℝ} (hp : 0 < p)
    (hgroup : ∀ i : ℕ, (p / 2) ^ K ≤
      P.real (groupGoodEv N M vr B δ η A Mp eps k t u K i)) :
    ∃ L : ℕ, 0 < L ∧ P.real (⋂ i ∈ Finset.range L,
        (groupGoodEv N M vr B δ η A Mp eps k t u K i)ᶜ) ≤ (1 / 10 : ℝ) := by
  have hq0 : 0 < (p / 2) ^ K := pow_pos (by positivity) K
  have hq1 : (p / 2) ^ K ≤ 1 := le_trans (hgroup 0) (probReal_le_one _)
  have hT := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 - (p / 2) ^ K by linarith)
    (show (1 : ℝ) - (p / 2) ^ K < 1 by linarith)
  have hev := (tendsto_order.1 hT).2 (1 / 10 : ℝ) (by norm_num)
  obtain ⟨L, hL, hL1⟩ := (hev.and (eventually_ge_atTop (1 : ℕ))).exists
  refine ⟨L, by omega, ?_⟩
  exact le_trans (no_group_prob_le hM vr B δ η A Mp eps k t u K L ht hgroup) hL.le

end Tail

end PhysicalScaleRatio

end TetrominoDeposition.Cell
