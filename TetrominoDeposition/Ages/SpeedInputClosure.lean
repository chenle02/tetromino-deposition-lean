/-
Le Chen. The derivative of the speed near slope zero (A04). Book, Chapter 14. Statement.
-/
module

public import TetrominoDeposition.Ages.SpeedInputTarget
public import TetrominoDeposition.Ages.SpeedInputDeriv
public import TetrominoDeposition.Ages.SpeedInputSpread
public import TetrominoDeposition.Ages.SpeedInputScales
public import TetrominoDeposition.Cell.SpatialLogClosure
public import TetrominoDeposition.Cell.Edge.Proof
public import TetrominoDeposition.Speed.LipschitzFromReach
public import TetrominoDeposition.Speed.ShortLimit
public import TetrominoDeposition.Speed.StrictNearZeroClosure

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Ages

open Graphical Cell Cell.Competition

universe v

namespace SpeedInputProof

/-- The second differences of the speed at small steps, uniformly on a band. -/
lemma bend_small {α : unitInterval} (hα : 0 < (α : ℝ)) (hc : CellAges.{v} α)
    (hs : SavingBand.{v} α) :
    ∃ B γ r₀ : ℝ, 0 < B ∧ 0 < γ ∧ 0 < r₀ ∧ AtFraction.{v} α fun X =>
      ∀ u : ℝ, |u| ≤ B → ∀ r : ℝ, 0 < r → r ≤ r₀ → bend X.speed r u ≤ r^γ * r := by
  obtain ⟨a₁, ha₁, hcell⟩ := hc
  obtain ⟨A, E, hA, hE, hage⟩ := hcell 27 (by norm_num)
  obtain ⟨U, δ, Z, s₀, hU, hδ, hδ1, hZ, hs₀, hsave⟩ := hs
  obtain ⟨c, d₀, t₀, hc0, hd₀, -, hlog⟩ :=
    spatialLog.{v} α (Subtype.coe_lt_coe.mp (by simpa using hα))
  set q := Real.sqrt (α:ℝ) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hα
  set M := min a₁ U with hM
  have hM0 : 0 < M := lt_min ha₁ hU
  set ε := min δ (1/8) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  have hε1 : ε ≤ 1/8 := min_le_right _ _
  obtain ⟨T₀, hT₀, hsc⟩ := scales (α := α) (ε := ε) (δ := δ) (c := c) (d₀ := d₀) (t₀ := t₀)
    (s₀ := s₀) (A := A) (E := E) (Z := Z) (q := q) (κ := M/2) hα α.2.2 hε0 hε1 (min_le_left _ _)
    hδ1 hc0 hd₀ hE hZ hq0 (by positivity)
  have hb : 0 < (1-ε)/2 := by linarith
  have hT00 : 0 < T₀ := by linarith
  refine ⟨M/2, ε/4/((1-ε)/2), T₀^(-((1-ε)/2)), by positivity, by positivity,
    Real.rpow_pos_of_pos hT00 _, fun Ω _ X hX u hu ρ hρ hρ1 => ?_⟩
  -- the age T that belongs to the step ρ
  obtain ⟨T, hT, hTρ⟩ : ∃ T : ℝ, T₀ ≤ T ∧ T^(-((1-ε)/2)) = ρ := by
    refine ⟨ρ^(-((1-ε)/2)⁻¹), ?_, ?_⟩
    · have h := Real.rpow_le_rpow_of_nonpos hρ hρ1 (z := -((1-ε)/2)⁻¹) (by
        rw [neg_nonpos]; positivity)
      rwa [← Real.rpow_mul hT00.le, neg_mul_neg, mul_inv_cancel₀ hb.ne', Real.rpow_one] at h
    · rw [← Real.rpow_mul hρ.le, neg_mul_neg, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  have hT1 : 1 ≤ T := hT₀.trans hT
  have hT0 : 0 < T := by linarith
  have hm : ρ^(ε/4/((1-ε)/2)) = T^(-(ε/4)) := by
    rw [← hTρ, ← Real.rpow_mul hT0.le]
    have h1ε : 1-ε ≠ 0 := fun h => by linarith
    congr 1
    field_simp
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hsc T hT
  simp only [hTρ] at k4 k6 k7 k10
  rw [hm]
  by_contra hcon
  have hm0 : 0 < T^(-(ε/4)) := Real.rpow_pos_of_pos hT0 _
  have hlip := Speed.speedLipschitz.{v} Ω X
  obtain ⟨b, m, h1, h2, h3, h4⟩ := exists_cell (g := X.speed) hρ hm0
    (fun x => by
      have := (Speed.speed_convex X).2 (mem_univ (x+ρ)) (mem_univ (x-ρ))
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      simp only [smul_eq_mul] at this
      rw [show 1/2*(x+ρ) + 1/2*(x-ρ) = x by ring] at this
      simp only [bend]; linarith)
    (fun x => by
      have a1 := (abs_le.1 (hlip (x+ρ) x)).2
      have a2 := (abs_le.1 (hlip (x-ρ) x)).2
      rw [add_sub_cancel_left, abs_of_pos hρ] at a1
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ] at a2
      simp only [bend]; linarith) (not_le.1 hcon).le
  have hbM : |b| + 3*ρ ≤ M := by
    have := abs_sub_abs_le_abs_sub b u
    linarith
  set s := T^(2/ε) with hsdef
  set n := ⌊T^(1-3*ε/2)⌋₊ with hn
  have hd := hage Ω X hX b ρ m T hρ k4 (hbM.trans (min_le_left _ _)) h3 h4 hT1
    (k5.trans (by gcongr)) (k6.trans (by gcongr)) (s-T) (by linarith)
  rw [add_sub_cancel] at hd
  have hbU : |b| ≤ U := by
    have := min_le_right a₁ U
    linarith
  have hXd : X.d = q := by simp only [Diagram.d, hX, hq]
  have hphys : (X.physical s : ℝ) = s/(α:ℝ) := by
    rw [Speed.physical_coe X (by linarith), hX]
  have hF : ∀ t, s₀ ≤ t → X.fluct t b ≤ Z * t^(1/2-δ) := fun t ht => hsave Ω X hX t ht b hbU
  have hL0 : 0 ≤ scoreMAD X.law X.N X.B (X.physical s) (b/X.d) :=
    integral_nonneg fun _ => abs_nonneg _
  have hL : scoreMAD X.law X.N X.B (X.physical s) (b/X.d) ≤ Z * s^(1/2-δ) / q := by
    have := hF s (k2.trans k1)
    rw [fluct_scale, hXd] at this
    rw [le_div_iff₀ hq0, hXd]; linarith
  have hJ0 : 0 ≤ siteSpread X.law X.N X.B (X.physical s) (b/X.d) n :=
    integral_nonneg fun _ => abs_nonneg _
  have hJ : siteSpread X.law X.N X.B (X.physical s) (b/X.d) n ≤
      (2 * (Z * T^(1/2-δ)) + n * (E * ρ)) / q := by
    have a1 := spread_le X s T b n
    have a2 := hF T k2
    have a3 : (n:ℝ) * X.ageDistance b s T ≤ n * (E * ρ) := by gcongr
    rw [spread_scale, hXd] at a1
    rw [le_div_iff₀ hq0, hXd]; linarith
  have hlow := (hlog Ω X.law X.N X.B (hX ▸ X.clocks) (X.physical s) (by rw [hphys]; exact k3)
    (b/X.d)).2 n k8 (by
      rw [hphys]
      exact le_trans (by gcongr) k9)
  rw [hphys] at hlow
  refine absurd (hlow.trans ?_) (not_le.2 k10)
  gcongr

end SpeedInputProof

open SpeedInputProof in
/-- A04: from the comparison of ages at a prescribed cell and the saving on a
band, the speed has a Hölder derivative near slope zero. -/
theorem speedInputSupply : SpeedInputSupply.{v} := by
  intro α hα hc hs
  obtain ⟨B, γ, r₀, hB, hγ, hr₀, hbend⟩ := bend_small hα hc hs
  obtain ⟨a₀, ha₀, hstrict, -⟩ := (Speed.strictNearZero.{v} α hα).2 Edge.edgeChord.{v}
  set a := min (min B a₀) 1 / 4 with ha
  have ha0 : 0 < a := by positivity
  have h4 : 4*a = min (min B a₀) 1 := by rw [ha]; ring
  have h4B : 4*a ≤ B := h4.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h4a : 4*a ≤ a₀ := h4.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h41 : 4*a ≤ 1 := h4.trans_le (min_le_right _ _)
  have hp : 0 < r₀^γ := Real.rpow_pos_of_pos hr₀ _
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ, 0 ≤ G ∧ AtFraction.{v} α fun X => X.speed 0 ≤ G := by
    by_cases hex : ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (X : Diagram Ω), X.α = α
    · obtain ⟨Ω₀, _, X₀, hX₀⟩ := hex
      refine ⟨|X₀.speed 0|, abs_nonneg _, fun Ω _ X hX => ?_⟩
      change X.speed 0 ≤ _
      rw [Diagram.speed_same X X₀ (hX.trans hX₀.symm)]
      exact le_abs_self _
    · exact ⟨0, le_rfl, fun Ω _ X hX => (hex ⟨Ω, _, X, hX⟩).elim⟩
  refine ⟨a, ⟨ha0, by linarith⟩, γ, hγ, (2 + 2/r₀^γ) + G, by positivity, fun Ω _ X hX => ?_⟩
  have hconv := Speed.speed_convex X
  have hlip := Speed.speedLipschitz.{v} Ω X
  have hh := holder_of_bend hconv hlip hγ hr₀ (hbend Ω X hX)
  refine ⟨hconv, (hstrict Ω X hX).subset (Icc_subset_Icc (by linarith) h4a) (convex_Icc _ _),
    Speed.speed_even X, hlip, (hG Ω X hX).trans (le_add_of_nonneg_left (by positivity)),
    fun u hu => ⟨(hh u (hu.trans h4B)).1, fun v hv => ?_⟩⟩
  refine ((hh u (hu.trans h4B)).2 v (hv.trans h4B)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG0)
    (Real.rpow_nonneg (abs_nonneg _) _)

end TetrominoDeposition.Ages
