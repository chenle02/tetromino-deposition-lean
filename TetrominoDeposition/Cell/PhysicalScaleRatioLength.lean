/-
Le Chen. One interval length-t upper path bound with displacement penalty and
|y| allowance, with measurable flow proxy and probability lower bound. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace PhysicalScaleRatio

/-- General pointwise equivalence of a convex |x - y| bound in weightsAt with
two linear flow bounds on the window (s, t'). -/
lemma abs_linear_flow_iff {n : Counts} {b : Marks} {s t' : Time} {y : ℤ} {u K : ℝ}
    (hn : good n) (hu : 0 ≤ u) :
    (∀ x q : ℤ, q ∈ weightsAt n b s t' x y → u * |(x : ℝ) - y| + (q : ℝ) ≤ K) ↔
    (flow realStep n b s (fun x : ℤ => u * ((x : ℝ) - y)) t' y ≤ K ∧
     flow realStep n b s (fun x : ℤ => u * ((y : ℝ) - (x : ℝ))) t' y ≤ K) := by
  constructor
  · intro h
    have hl1 : ∀ x q : ℤ, q ∈ weightsAt n b s t' x y →
        u * ((x : ℝ) - y) + (q : ℝ) ≤ K := by
      intro x q hq
      have h' := h x q hq
      have hm := mul_le_mul_of_nonneg_left (le_abs_self ((x : ℝ) - (y : ℝ))) hu
      linarith
    have hl2 : ∀ x q : ℤ, q ∈ weightsAt n b s t' x y →
        u * ((y : ℝ) - (x : ℝ)) + (q : ℝ) ≤ K := by
      intro x q hq
      have h' := h x q hq
      have hm := mul_le_mul_of_nonneg_left (neg_le_abs ((x : ℝ) - (y : ℝ))) hu
      have he : u * (-((x : ℝ) - (y : ℝ))) = u * ((y : ℝ) - (x : ℝ)) := by ring
      linarith
    exact ⟨flow_le_of_weights hn _ hl1, flow_le_of_weights hn _ hl2⟩
  · rintro ⟨hf1, hf2⟩ x q hq
    have e1 := weights_le_flow hn (fun x : ℤ => u * ((x : ℝ) - y)) hq
    have e2 := weights_le_flow hn (fun x : ℤ => u * ((y : ℝ) - (x : ℝ))) hq
    have h1' : u * ((x : ℝ) - (y : ℝ)) + (q : ℝ) ≤ K := le_trans e1 hf1
    have h2' : u * ((y : ℝ) - (x : ℝ)) + (q : ℝ) ≤ K := le_trans e2 hf2
    rw [add_comm]
    refine (q_add_abs_le_iff (q := (q : ℝ)) (d := (x : ℝ) - (y : ℝ)) hu).mpr ⟨by linarith, ?_⟩
    have he : u * (-((x : ℝ) - (y : ℝ))) = u * ((y : ℝ) - (x : ℝ)) := by ring
    rw [he]
    exact h2'

/-- Every integer y lies in one of the bands centred at m*R of radius R. -/
lemma band_exists_cover {R : ℝ} (hR : 0 < R) (y : ℤ) :
    ∃ m : ℤ, |(y : ℝ) - (m : ℝ) * R| ≤ R := by
  refine ⟨⌊(y : ℝ) / R⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 : ((⌊(y : ℝ) / R⌋ : ℤ) : ℝ) * R ≤ (y : ℝ) := (le_div_iff₀ hR).mp (Int.floor_le _)
    linarith
  · have h2' := (div_lt_iff₀ hR).mp (Int.lt_floor_add_one ((y : ℝ) / R))
    linarith [h2']

/-- For y in band m of radius R, ((natAbs m) - 1) * R is at most |y|. -/
lemma band_L_le_abs_y {R : ℝ} (hR : 0 < R) {m y : ℤ}
    (hy : |(y : ℝ) - (m : ℝ) * R| ≤ R) :
    ((m.natAbs : ℝ) - 1) * R ≤ |(y : ℝ)| := by
  have aux : (hR' : 0 < R) → ∀ (n : ℕ) (m' : ℤ), (m' = (n : ℤ) ∨ m' = -(n : ℤ)) →
      |(y : ℝ) - (m' : ℝ) * R| ≤ R → ((n : ℝ) - 1) * R ≤ |(y : ℝ)| := by
    intro hR' n m' hm hy'
    rcases hm with rfl | rfl
    · simp only [Int.cast_natCast] at hy'
      have hL : ((n : ℝ) - 1) * R = (n : ℝ) * R - R := by ring
      have hlo := (abs_le.mp hy').1
      have hya := le_abs_self (y : ℝ)
      rw [hL]
      linarith
    · simp only [Int.cast_neg, Int.cast_natCast] at hy'
      have hL : ((n : ℝ) - 1) * R = (n : ℝ) * R - R := by ring
      have hhi := (abs_le.mp hy').2
      have hya := neg_le_abs (y : ℝ)
      rw [hL]
      have hneg : (n : ℝ) * R - R ≤ -(y : ℝ) := by linarith
      linarith
  exact aux hR m.natAbs m (by omega) hy

/-- Window (s, t') upper path bound with duration (t' - s). -/
def upperPathBound (n : Counts) (b : Marks) (v0 Bs Mp eps k : ℝ) (s t' : Time) : Prop :=
  ∀ x y q : ℤ, q ∈ weightsAt n b s t' x y →
    (q : ℝ) - ((t' : ℝ) - (s : ℝ)) * v0 ≤
      Mp * Bs + eps * |(y : ℝ)| / (k * Bs) - |(x : ℝ) - y| / (2 * Bs)

/-- Measurable flow proxy on a Counts × Marks record for upperPathBound. -/
def measUpperPathSet (v0 Bs Mp eps k : ℝ) (s t' : Time) : Set (Counts × Marks) :=
  ⋂ (y : ℤ), {r : Counts × Marks |
    flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((x : ℝ) - y)) t' y ≤
      ((t' : ℝ) - (s : ℝ)) * v0 + Mp * Bs + eps * |(y : ℝ)| / (k * Bs) ∧
    flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((y : ℝ) - (x : ℝ))) t' y ≤
      ((t' : ℝ) - (s : ℝ)) * v0 + Mp * Bs + eps * |(y : ℝ)| / (k * Bs)}

lemma measurableSet_measUpperPathSet (v0 Bs Mp eps k : ℝ) (s t' : Time) :
    MeasurableSet (measUpperPathSet v0 Bs Mp eps k s t') := by
  apply MeasurableSet.iInter
  intro y
  change MeasurableSet
    ({r : Counts × Marks | flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((x : ℝ) - y)) t' y ≤ ((t' : ℝ) - (s : ℝ)) * v0 + Mp * Bs + eps * |(y : ℝ)| / (k * Bs)} ∩
     {r : Counts × Marks | flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * Bs)) * ((y : ℝ) - (x : ℝ))) t' y ≤ ((t' : ℝ) - (s : ℝ)) * v0 + Mp * Bs + eps * |(y : ℝ)| / (k * Bs)})
  apply MeasurableSet.inter
  · exact measurableSet_le (measurable_flow_on_record _ _ _ _) measurable_const
  · exact measurableSet_le (measurable_flow_on_record _ _ _ _) measurable_const

lemma upperPath_mem_iff_meas {n : Counts} {b : Marks} {v0 Bs Mp eps k : ℝ}
    {s t' : Time} (hn : good n) (hBs : 0 < Bs) :
    upperPathBound n b v0 Bs Mp eps k s t' ↔
      (n, b) ∈ measUpperPathSet v0 Bs Mp eps k s t' := by
  have hu : 0 ≤ 1 / (2 * Bs) := by positivity
  have halg : ∀ (y x q : ℤ), ((q : ℝ) - ((t' : ℝ) - (s : ℝ)) * v0 ≤
      Mp * Bs + eps * |(y : ℝ)| / (k * Bs) - |(x : ℝ) - y| / (2 * Bs)) ↔
      ((1 / (2 * Bs)) * |(x : ℝ) - (y : ℝ)| + (q : ℝ) ≤
        ((t' : ℝ) - (s : ℝ)) * v0 + Mp * Bs + eps * |(y : ℝ)| / (k * Bs)) := by
    intro y x q
    have hr : (1 / (2 * Bs)) * |(x : ℝ) - y| = |(x : ℝ) - y| / (2 * Bs) := by ring
    rw [hr]
    constructor <;> intro h <;> linarith
  simp only [upperPathBound, measUpperPathSet, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h y
    apply (abs_linear_flow_iff hn hu).mp
    intro x q hq
    exact (halg y x q).mp (h x y q hq)
  · intro h x y q hq
    have hy := h y
    have hy' := (abs_linear_flow_iff hn hu).mpr hy x q hq
    exact (halg y x q).mpr hy'

/-- One window (0, t] upper path bound probability lower bound from IntervalPenalty
at horizon t, with failure probability at most τ. -/
lemma exists_upperPath_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {M : Ω → Bits}
    {v0r : ℝ} {Bf : ℝ → ℝ} {t₀ C c : ℝ} {t : Time} {eps k τ : ℝ}
    (hM : MarkedClocks α P N M)
    (hIP : IntervalPenalty P N M v0r Bf t₀ C c)
    (hC : 0 < C) (hc : 0 < c) (ht : t₀ ≤ (t : ℝ)) (hBt : 0 < Bf (t : ℝ))
    (hε : 0 < eps) (hk : 0 < k) (hτ : 0 < τ) :
    ∃ Mp : ℝ, 0 < Mp ∧
      1 - τ ≤ P.real {ω : Ω | upperPathBound (N ω) (marks (M ω)) v0r (Bf (t : ℝ)) Mp eps k 0 t} := by
  have hαs : 0 < eps / k := div_pos hε hk
  obtain ⟨Mp, hMpL, hMbound⟩ := exists_intervalPenalty_band_union_small
    (C := C) (c := c) (α := eps / k) (τ := τ) hC hc hαs hτ 1
  have hMp1 : 1 ≤ Mp := le_trans (le_max_left 1 (1 + eps / k)) hMpL
  refine ⟨Mp, lt_of_lt_of_le one_pos hMp1, ?_⟩
  let Bad : Set Ω := ⋃ m : ℤ, intervalEvent N M v0r Bf t ((m : ℝ) * Bf (t : ℝ) ^ 2)
    (Mp + (eps / k) * ((m.natAbs : ℝ) - 1))
  let G : Set Ω := {ω : Ω | (N ω, marks (M ω)) ∈
    measUpperPathSet v0r (Bf (t : ℝ)) Mp eps k 0 t}
  have hGmeas : MeasurableSet G :=
    (measurableSet_measUpperPathSet v0r (Bf (t : ℝ)) Mp eps k 0 t).preimage
      (hM.1.1.prodMk (marks_meas.comp hM.2.1))
  have hBand := intervalPenalty_band_union_bound (v := fun _ => v0r) (B := Bf) (M' := Mp)
    (α := eps / k) hIP hC hc hαs ht (le_trans (le_max_right 1 (1 + eps / k)) hMpL)
  have hBadprob : P.real Bad ≤ τ := le_trans hBand hMbound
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
        have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
        rw [hzero, sub_zero, hscale] at hout
        have hform : eps / (k * Bf (t : ℝ)) * |(y : ℝ)| =
            eps * |(y : ℝ)| / (k * Bf (t : ℝ)) := by
          simp only [div_eq_mul_inv]
          ring
        rw [hform] at hallow
        rw [hzero, sub_zero]
        linarith
      exact (upperPath_mem_iff_meas (n := N ω) (b := marks (M ω))
        (v0 := v0r) (Bs := Bf (t : ℝ)) (Mp := Mp) (eps := eps) (k := k)
        (s := (0 : Time)) (t' := t) hg hBt).mp hup
    · exact Or.inr hg
  have hg : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hω.1
  have hae : G =ᵐ[P] {ω : Ω | upperPathBound (N ω) (marks (M ω)) v0r (Bf (t : ℝ)) Mp eps k 0 t} := by
    filter_upwards [hg] with ω hω
    exact (upperPath_mem_iff_meas (b := marks (M ω)) (v0 := v0r) (Bs := Bf (t : ℝ)) (Mp := Mp) (eps := eps) (k := k) (s := (0 : Time)) (t' := t) hω hBt).symm
  have hPeq : P.real G = P.real {ω : Ω | upperPathBound (N ω) (marks (M ω)) v0r (Bf (t : ℝ)) Mp eps k 0 t} :=
    congrArg ENNReal.toReal (measure_congr hae)
  rw [hPeq] at hGprob
  exact hGprob

end PhysicalScaleRatio

end TetrominoDeposition.Cell
