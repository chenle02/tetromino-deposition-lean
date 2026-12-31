/-
Le Chen. Non-circular joint probability bound p_A/2 for block events on (a, a+t], uniform in
the start a and with M' chosen before A via positive association. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioShiftReal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace PhysicalScaleRatio

lemma shortMeasSet_real_eq_concrete {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {M : Ω → Bits} (hM : MarkedClocks α P N M)
    (vr B δ η A : ℝ) (s t' : Time) (hB : 0 < B) (hη : 0 < η) :
    P.real (shortMeasSet N M vr B δ η s t' A) =
      P.real {ω : Ω | shortfallWinBound (N ω) (marks (M ω)) vr B δ η s t' A} := by
  apply measureReal_congr
  have hg : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hω.1
  filter_upwards [hg] with ω hω
  exact shortMeasSet_mem_iff hω hB hη

lemma upperMeasSet_real_eq_concrete {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {M : Ω → Bits} (hM : MarkedClocks α P N M)
    (vr B Mp eps k : ℝ) (s t' : Time) (hB : 0 < B) :
    P.real (upperMeasSet N M vr B Mp eps k s t') =
      P.real {ω : Ω | upperPathBound (N ω) (marks (M ω)) vr B Mp eps k s t'} := by
  apply measureReal_congr
  have hg : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hω.1
  filter_upwards [hg] with ω hω
  exact upperMeasSet_mem_iff hω hB

/-- Joint association bound for the measurable block event at (0, t]. -/
lemma blockMeasSet_assoc_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {M : Ω → Bits} (hM : MarkedClocks α P N M)
    (vr B δ η A Mp eps k : ℝ) (t : Time) (hB : 0 < B) (hη : 0 < η) :
    P.real (shortMeasSet N M vr B δ η 0 t A) *
      P.real (upperMeasSet N M vr B Mp eps k 0 t) ≤
      P.real (blockMeasSet N M vr B δ η A Mp eps k 0 t) := by
  have hassoc := short_up_assoc_real hM vr B δ η A Mp eps k t
  have hS : P.real (shortMeasSet N M vr B δ η 0 t A) =
      P.real (shortfallGoodSet N M vr B δ η t A) := by
    have h1 := shortMeasSet_real_eq_concrete hM vr B δ η A 0 t hB hη
    have h2 : {ω : Ω | shortfallWinBound (N ω) (marks (M ω)) vr B δ η 0 t A} =
        shortfallGoodSet N M vr B δ η t A := by
      ext ω
      have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
      simp [shortfallWinBound, shortfallGoodSet, hzero]
    rwa [h2] at h1
  have hU := upperMeasSet_real_eq_concrete hM vr B Mp eps k 0 t hB
  have hI : P.real (blockMeasSet N M vr B δ η A Mp eps k 0 t) =
      P.real (shortfallGoodSet N M vr B δ η t A ∩
        {ω : Ω | upperPathBound (N ω) (marks (M ω)) vr B Mp eps k 0 t}) := by
    apply measureReal_congr
    have hg : ∀ᵐ ω ∂P, good (N ω) := by
      filter_upwards [search_event (cell_inputs hM).1] with ω hω
      exact hω.1
    filter_upwards [hg] with ω hω
    have hb := blockMeasSet_mem_iff (N := N) (M := M) (vr := vr) (B := B)
      (δ := δ) (η := η) (A := A) (Mp := Mp) (eps := eps) (k := k)
      (s := (0 : Time)) (t' := t) (ω := ω) hω hB hη
    have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
    rw [hb]
    change (shortfallWinBound (N ω) (marks (M ω)) vr B δ η 0 t A ∧
        upperPathBound (N ω) (marks (M ω)) vr B Mp eps k 0 t) ↔
      (ω ∈ shortfallGoodSet N M vr B δ η t A ∧ ω ∈ {ω : Ω | upperPathBound (N ω) (marks (M ω)) vr B Mp eps k 0 t})
    simp only [shortfallWinBound, shortfallGoodSet, Set.mem_ofPred_eq, hzero, sub_zero]
  rw [← hS, ← hU, ← hI] at hassoc
  exact hassoc

/-- Fixed-Mp upper path probability lower bound on (0, t] (from IntervalPenalty band sum). -/
lemma upperMeasSet_prob_ge_fixedMp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Bits}
    {v0r : ℝ} {Bf : ℝ → ℝ} {t₀ C c : ℝ} {t : Time} {Mp eps k τ : ℝ}
    (hM : MarkedClocks α P N M)
    (hIP : IntervalPenalty P N M v0r Bf t₀ C c)
    (hC : 0 < C) (hc : 0 < c) (ht : t₀ ≤ (t : ℝ)) (hBt : 0 < Bf (t : ℝ))
    (hε : 0 < eps) (hk : 0 < k) (hMpL : 1 + eps / k ≤ Mp)
    (hBbound : ((2 * C * Real.exp (c * (eps / k))) *
        (1 - Real.exp (-(c * (eps / k))))⁻¹) * Real.exp (-(c * Mp)) ≤ τ) :
    1 - τ ≤ P.real (upperMeasSet N M v0r (Bf (t : ℝ)) Mp eps k 0 t) := by
  have hαs : 0 < eps / k := div_pos hε hk
  let Bad : Set Ω := ⋃ m : ℤ, intervalEvent N M v0r Bf t ((m : ℝ) * Bf (t : ℝ) ^ 2)
    (Mp + (eps / k) * ((m.natAbs : ℝ) - 1))
  let G : Set Ω := upperMeasSet N M v0r (Bf (t : ℝ)) Mp eps k 0 t
  have hGmeas : MeasurableSet G :=
    upperMeasSet_measurable hM v0r (Bf (t : ℝ)) Mp eps k 0 t
  have hBand := intervalPenalty_band_union_bound (v := fun _ => v0r) (B := Bf)
    (M' := Mp) (α := eps / k) hIP hC hc hαs ht hMpL
  have hBadprob : P.real Bad ≤ τ := le_trans hBand hBbound
  have hnull : P.real {ω : Ω | ¬ good (N ω)} = 0 := real_not_good_eq_zero hM
  have hGprob : 1 - τ ≤ P.real G := by
    apply measureReal_ge_of_bad_subset hGmeas hnull (Bad := Bad)
      (Null := {ω : Ω | ¬ good (N ω)}) _ hBadprob
    intro ω hω
    have hwnot : ω ∉ G := hω
    by_cases hg : good (N ω)
    · left
      by_contra hnotBad
      apply hwnot
      have hup : upperPathBound (N ω) (marks (M ω)) v0r (Bf (t : ℝ)) Mp eps k 0 t := by
        intro x y q hq
        have hno : ∀ m : ℤ, ω ∉ intervalEvent N M v0r Bf t
            ((m : ℝ) * Bf (t : ℝ) ^ 2) (Mp + (eps / k) * ((m.natAbs : ℝ) - 1)) := by
          intro m hm
          exact hnotBad (Set.mem_iUnion.mpr ⟨m, hm⟩)
        obtain ⟨m, hym⟩ := band_exists_cover (R := Bf (t : ℝ) ^ 2)
          (by positivity : 0 < Bf (t : ℝ) ^ 2) y
        have hout := intervalEvent_outside_bound (hno m) (by simp : (0 : Time) ≤ t)
          (x := x) (y := y) (q := q) (by simpa using hym) hq
        have hL := band_L_le_abs_y (R := Bf (t : ℝ) ^ 2)
          (by positivity : 0 < Bf (t : ℝ) ^ 2) hym
        have hscale : (Mp + (eps / k) * ((m.natAbs : ℝ) - 1)) * Bf (t : ℝ) =
            Mp * Bf (t : ℝ) + (eps / (k * Bf (t : ℝ))) *
              (((m.natAbs : ℝ) - 1) * Bf (t : ℝ) ^ 2) := by
          field_simp [ne_of_gt hBt, ne_of_gt hk]
        have hallow : (eps / (k * Bf (t : ℝ))) *
            (((m.natAbs : ℝ) - 1) * Bf (t : ℝ) ^ 2) ≤
            (eps / (k * Bf (t : ℝ))) * |(y : ℝ)| :=
          mul_le_mul_of_nonneg_left hL (by positivity)
        have hform : eps / (k * Bf (t : ℝ)) * |(y : ℝ)| =
            eps * |(y : ℝ)| / (k * Bf (t : ℝ)) := by
          simp only [div_eq_mul_inv]
          ring
        rw [hform] at hallow
        have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
        rw [hzero, sub_zero, hscale] at hout
        rw [hzero, sub_zero]
        linarith
      exact (upperMeasSet_mem_iff hg hBt).mpr hup
    · exact Or.inr hg
  exact hGprob

/-- Shortfall probability lower bound on (a, a+t] for the flow proxy set, from ScaleShortfallInput. -/
lemma shortMeasSet_prob_ge {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {v B : ℝ → ℝ}
    (hSS : ScaleShortfallInput.{u} α v B) (hB : ∀ s, 0 < s → 0 < B s)
    {N : Ω → Counts} {M : Ω → Bits} (hM : MarkedClocks α P N M) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ A : ℝ, 1 ≤ A → ∃ p t₁ : ℝ, 0 < p ∧ 1 ≤ t₁ ∧
        ∀ (t : Time), t₁ ≤ (t : ℝ) → ∀ (a : Time),
          p ≤ P.real (shortMeasSet N M (v 0) (B (t : ℝ)) δ η a (a + t) A) := by
  obtain ⟨δ, η, hδ, hη, hA⟩ := shortfall_shift_prob_ge hSS hB hM
  refine ⟨δ, η, hδ, hη, ?_⟩
  intro A hA1
  obtain ⟨p, t₁, hp, ht₁, hbound⟩ := hA A hA1
  refine ⟨p, t₁, hp, ht₁, ?_⟩
  intro t ht a
  have hconc := hbound t ht a
  have hshortWin : {ω : Ω | ∀ x y q : ℤ,
      |(y : ℝ)| ≤ A * (B (t : ℝ)) ^ 2 →
      q ∈ weightsAt (N ω) (marks (M ω)) a (a + t) x y →
      (q : ℝ) - (t : ℝ) * (v 0) + η * |(x : ℝ) - y| / B (t : ℝ) ≤ -δ * B (t : ℝ)} =
      {ω : Ω | shortfallWinBound (N ω) (marks (M ω)) (v 0) (B (t : ℝ)) δ η a (a + t) A} := by
    ext ω
    simp [shortfallWinBound]
  rw [hshortWin] at hconc
  rw [shortMeasSet_real_eq_concrete hM (v 0) (B (t : ℝ)) δ η A a (a + t)
    (hB (t : ℝ) (lt_of_lt_of_le (by linarith) ht)) hη]
  exact hconc

/-- Uniform joint block probability bound: δ, η from shortfall input; for each eps, k
a single Mp chosen before A; for each A the shortfall p and t₁; then every duration
t above thresholds and every start a give P.real block >= p / 2. -/
theorem block_prob_witnesses {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {v B : ℝ → ℝ}
    (hSS : ScaleShortfallInput.{u} α v B) (hFB : FixedTailBounds.{u} α v B)
    (hBpos : ∀ s, 0 < s → 0 < B s) {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) :
    ∃ t₀ : ℝ, ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ (eps k : ℝ), 0 < eps → 0 < k →
        ∃ Mp : ℝ, 0 < Mp ∧
          ∀ (A : ℝ), 1 ≤ A → ∃ p t₁ : ℝ, 0 < p ∧ 1 ≤ t₁ ∧
            ∀ (t : Time), max t₁ t₀ ≤ (t : ℝ) → ∀ (a : Time),
              p / 2 ≤ P.real (blockMeasSet N M (v 0) (B (t : ℝ)) δ η A Mp eps k a (a + t)) := by
  obtain ⟨hDir, t₀p, C, c, hC, hc, hall⟩ := hFB
  obtain ⟨δ, η, hδ, hη, hSSA⟩ := shortMeasSet_prob_ge hSS hBpos hM
  refine ⟨t₀p, δ, η, hδ, hη, ?_⟩
  intro eps k hε hk
  have hαs : 0 < eps / k := div_pos hε hk
  obtain ⟨Mp, hMpL, hMbound⟩ := exists_intervalPenalty_band_union_small
    (C := C) (c := c) (α := eps / k) (τ := 1 / 2) hC hc hαs (by norm_num) 1
  have hMp1 : 1 ≤ Mp := le_trans (le_max_left 1 (1 + eps / k)) hMpL
  refine ⟨Mp, lt_of_lt_of_le one_pos hMp1, ?_⟩
  intro A hA1
  obtain ⟨p, t₁, hp, ht₁, hshort⟩ := hSSA A hA1
  refine ⟨p, t₁, hp, ht₁, ?_⟩
  intro t ht a
  have ht₁' : t₁ ≤ (t : ℝ) := le_trans (le_max_left t₁ t₀p) ht
  have ht₀' : t₀p ≤ (t : ℝ) := le_trans (le_max_right t₁ t₀p) ht
  have hBt : 0 < B (t : ℝ) := hBpos (t : ℝ) (lt_of_lt_of_le (by linarith) ht₁')
  have hIP := (hall Ω P N M hM).1
  have hUp0 : 1 - (1 / 2 : ℝ) ≤ P.real (upperMeasSet N M (v 0) (B (t : ℝ)) Mp eps k 0 t) :=
    upperMeasSet_prob_ge_fixedMp hM hIP hC hc ht₀' hBt hε hk
      (le_trans (le_max_right 1 (1 + eps / k)) hMpL) hMbound
  have hUp0' : (1 / 2 : ℝ) ≤ P.real (upperMeasSet N M (v 0) (B (t : ℝ)) Mp eps k 0 t) := by
    linarith [hUp0]
  have hSa := hshort t ht₁' a
  have hShortA : p ≤ P.real (shortMeasSet N M (v 0) (B (t : ℝ)) δ η 0 t A) := by
    rw [← shortMeasSet_shift_real hM (v 0) (B (t : ℝ)) δ η A a t]
    exact hSa
  have hassoc := blockMeasSet_assoc_zero hM (v 0) (B (t : ℝ)) δ η A Mp eps k t hBt hη
  have hprod : p * (1 / 2 : ℝ) ≤
      P.real (shortMeasSet N M (v 0) (B (t : ℝ)) δ η 0 t A) *
        P.real (upperMeasSet N M (v 0) (B (t : ℝ)) Mp eps k 0 t) :=
    mul_le_mul hShortA hUp0' (by norm_num) (le_trans hp.le hShortA)
  have hblockA := blockMeasSet_shift_real hM (v 0) (B (t : ℝ)) δ η A Mp eps k a t
  rw [hblockA]
  have hhalf : p / 2 = p * (1 / 2) := by ring
  rw [hhalf]
  exact le_trans hprod hassoc

end PhysicalScaleRatio

end TetrominoDeposition.Cell
