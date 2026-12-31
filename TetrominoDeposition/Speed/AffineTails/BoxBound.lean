/-
Le Chen. Unit (iii) AffineTails: internal box bound E:power-affine-box. An interval of outputs
whose centred score is large extends through a fresh connecting leg of nonnegative weight to
one fixed output, where Markov's inequality and `hn` apply.
-/
module

public import TetrominoDeposition.Speed.AffineTails.ExtendBox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

universe v

/-- A maximizing `x, q` witness for `affineScore` on `(0, s]` on good exact-depth records. -/
lemma affineScore_max_witness {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) {u ν θ : ℝ} {y : ℤ} {s : Time} {ω : S}
    (hn : good (N ω)) (he : exactDepth (N ω)) :
    ∃ x q : ℤ, passage (N ω) (marks (B ω)) (0 : Time) s x y = (↑q : WithBot ℤ) ∧
      affineScore P N B u ν θ y s ω =
        (q : ℝ) + (u + θ) * ((x : ℝ) - (y : ℝ)) -
          (s : ℝ) * (velocity P N (marks ∘ B) u + ν * θ) := by
  have hmax := (score_is_max (b := marks (B ω)) (z := y) (w := initialWindow s)
    (side := .output) (u := u + θ) hn he).1
  obtain ⟨p, hmem, heq⟩ := hmax
  obtain ⟨i, q⟩ := p
  have hpass : passage (N ω) (marks (B ω)) (0 : Time) s (y + i) y = (↑q : WithBot ℤ) := by
    have h0 := hmem
    simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish, initialWindow] at h0
    simpa using h0
  refine ⟨y + i, q, hpass, ?_⟩
  have hp : pay .output (u + θ) (i, q) = (q : ℝ) + (u + θ) * (i : ℝ) := pay_output_sub (u + θ) i q
  have hline : lineScore (N ω) (marks (B ω)) y (initialWindow s) .output (u + θ) =
      (q : ℝ) + (u + θ) * (i : ℝ) := by
    rw [← hp]
    exact heq.symm
  simp only [affineScore, scoreFromZero, Function.comp_apply]
  rw [hline]
  push_cast
  ring

/-- Elementary bound `(L + 1) e^{-L} ≤ 4 / L` for `L ≥ 1`. -/
lemma add_one_mul_exp_neg_le {L : ℝ} (hL : (1 : ℝ) ≤ L) :
    (L + 1) * Real.exp (-L) ≤ 4 / L := by
  have hL0 : (0 : ℝ) ≤ L := le_trans zero_le_one hL
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL
  have hexp : (0 : ℝ) < Real.exp L := Real.exp_pos _
  have hsq : L ^ 2 / 2 ≤ Real.exp L := by
    have h := Real.sum_le_exp_of_nonneg hL0 3
    simp [Finset.sum_range_succ] at h
    nlinarith [sq_nonneg L]
  have heq : (L + 1) * Real.exp (-L) = (L + 1) / Real.exp L := by
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [heq]
  apply (div_le_div_iff₀ hexp hLpos).mpr
  nlinarith [hsq]

/-- Box bound at a free threshold `R` with `L ≤ R - loss`, connection duration `m`
with `2 L ≤ d m`, and `M D ≤ L`. -/
lemma box_bound_free {α : unitInterval} (hα : 0 < (α : ℝ))
    {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B)
    (C_N : ℝ) (hd : NearbySpec.{v} C_N) (hC_N : 0 < C_N)
    {u ν hfrac : ℝ} (hfrac_pos : 0 < hfrac)
    (hvel : ∀ θ : ℝ, |θ| ≤ hfrac → velocity P N (marks ∘ B) (u + θ) =
      velocity P N (marks ∘ B) u + ν * θ)
    {θ : ℝ} (hθ : |θ| ≤ hfrac)
    (d : ℝ) (_hd_pos : 0 < d)
    (hconn_bound : ∀ (a : Time) (m : ℕ) (x y : ℤ),
      P.real {ω | passage (N ω) (marks (B ω)) a (a + (m : Time)) x y <
        (0 : WithBot ℤ)} ≤ Real.exp (|((x - y : ℤ) : ℝ)| - d * (m : ℝ)))
    {T D : ℝ} (hT : 1 ≤ T) (hD : 1 ≤ D)
    (hD_eq : D = horizonScale (affineMean P N B u) T)
    {s : Time} {M R : ℝ} {m L : ℕ} {J : Finset ℤ} {y_c : ℤ}
    (hM : (1 : ℝ) ≤ M) (hL : (1 : ℝ) ≤ (L : ℝ))
    (hMLD : M * D ≤ (L : ℝ))
    (hRL : (L : ℝ) ≤ R - (|u + θ| * (L : ℝ) + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|))
    (hdm : 2 * (L : ℝ) ≤ d * (m : ℝ))
    (hJcard : (J.card : ℝ) ≤ (L : ℝ) + 1)
    (hJdist : ∀ y ∈ J, |((y : ℝ) - (y_c : ℝ))| ≤ (L : ℝ))
    (hhor : (s : ℝ) + (m : ℝ) ≤ 2 * T) :
    P.real {ω | ∃ y ∈ J, R < affineScore P N B u ν θ y s ω} ≤
      (C_N * (2 : ℝ) ^ ((3 : ℝ) / 4) + 4) / M := by
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le one_pos hL
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD
  have hR_pos : (0 : ℝ) < R - (|u + θ| * (L : ℝ) + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|) :=
    lt_of_lt_of_le hLpos hRL
  set G := {ω | (R - (|u + θ| * (L : ℝ) + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|)) ≤
      |winAffineScore P N B u ν θ y_c (⟨(0, s + (m : Time)), bot_le⟩ : Window) ω|} with hG_def
  set F : ℤ → Set S := fun y =>
    {ω | passage (N ω) (marks (B ω)) s (s + (m : Time)) y y_c < (0 : WithBot ℤ)} with hF_def
  set E := {ω | ∃ y ∈ J, R < affineScore P N B u ν θ y s ω} with hE_def
  have hsub : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ G ∪ (⋃ y ∈ J, F y) := by
    have hae := search_event (cell_inputs h).1
    filter_upwards [hae] with ω hω hEmem
    simp only [hE_def, Set.mem_ofPred_eq] at hEmem
    obtain ⟨y, hyJ, hscore⟩ := hEmem
    by_cases hFy : ω ∈ F y
    · have hmemU : ω ∈ (⋃ y' ∈ J, F y') :=
        Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hyJ, hFy⟩⟩
      exact Or.inr hmemU
    · have hmemG : ω ∈ G := by
        have hFnot : ¬ (passage (N ω) (marks (B ω)) s (s + (m : Time)) y y_c <
            (0 : WithBot ℤ)) := by simpa [hF_def] using hFy
        obtain ⟨x, q₁, hpass₁, haff_eq⟩ :=
          affineScore_max_witness P N B (u := u) (ν := ν) (θ := θ) (y := y) (s := s) (ω := ω) hω.1 hω.2
        have hjoin := winScore_lower_of_join (P := P) (u := u) (ν := ν) (θ := θ)
          (x := x) (y := y) (y_c := y_c) (q₁ := q₁) (s := s) (m := m) (L := (L : ℝ))
          (by positivity : (0 : ℝ) ≤ (L : ℝ)) (by positivity : (0 : ℝ) ≤ (m : ℝ))
          (hJdist y hyJ) ω hω.1 hω.2 hpass₁ hFnot
        have hpc_gt : R < (q₁ : ℝ) + (u + θ) * ((x : ℝ) - (y : ℝ)) -
            (s : ℝ) * (velocity P N (marks ∘ B) u + ν * θ) := by
          rw [← haff_eq]
          exact hscore
        have hwle : (R - (|u + θ| * (L : ℝ) + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|)) ≤
            winAffineScore P N B u ν θ y_c (⟨(0, s + (m : Time)), bot_le⟩ : Window) ω := by
          linarith
        have habsle := le_abs_self (winAffineScore P N B u ν θ y_c
          (⟨(0, s + (m : Time)), bot_le⟩ : Window) ω)
        exact hwle.trans habsle
      exact Or.inl hmemG
  have hP1 : P.real E ≤ P.real G + ∑ y ∈ J, P.real (F y) := by
    calc P.real E ≤ P.real (G ∪ (⋃ y ∈ J, F y)) := by
          have hfinU : P (G ∪ (⋃ y ∈ J, F y)) ≠ ⊤ := measure_ne_top P _
          apply ENNReal.toReal_mono hfinU
          apply measure_mono_ae
          filter_upwards [hsub] with ω hsubω
          exact hsubω
      _ ≤ P.real G + P.real (⋃ y ∈ J, F y) := measureReal_union_le _ _
      _ ≤ P.real G + ∑ y ∈ J, P.real (F y) :=
          add_le_add le_rfl (measureReal_biUnion_finset_le (μ := P) J F)
  have hT2 : (1 : ℝ) ≤ 2 * T := by linarith
  have hsT2 : (((s + (m : Time)) - (0 : Time) : Time) : ℝ) ≤ 2 * T := by
    have heq : ((s + (m : Time) : Time) - (0 : Time)) = s + (m : Time) := tsub_zero _
    rw [heq]
    push_cast
    exact hhor
  have hn_suf := suffix_abs_integral_le_of_hn hα h C_N hd hfrac_pos hvel hT2
    (a := (0 : Time)) (s := s + (m : Time)) (show (0 : Time) ≤ s + (m : Time) from bot_le)
    hsT2 hθ y_c
  have hD2 : horizonScale (affineMean P N B u) (2 * T) ≤
      (2 : ℝ) ^ ((3 : ℝ) / 4) * horizonScale (affineMean P N B u) T :=
    horizonScale_mul_le hα h u hT (by norm_num : (1 : ℝ) ≤ 2)
  have hD2' : horizonScale (affineMean P N B u) (2 * T) ≤
      (2 : ℝ) ^ ((3 : ℝ) / 4) * D := by rw [hD_eq]; exact hD2
  have hint_le : (∫ ω, |winAffineScore P N B u ν θ y_c
      (⟨(0, s + (m : Time)), bot_le⟩ : Window) ω| ∂P) ≤ C_N * ((2 : ℝ) ^ ((3 : ℝ) / 4) * D) :=
    hn_suf.2.trans (mul_le_mul_of_nonneg_left hD2' hC_N.le)
  have hPG : P.real G ≤ (∫ ω, |winAffineScore P N B u ν θ y_c
      (⟨(0, s + (m : Time)), bot_le⟩ : Window) ω| ∂P) / (R -
        (|u + θ| * (L : ℝ) + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|)) :=
    markov_abs_real_le hn_suf.1 hR_pos
  have hrat : (C_N * ((2 : ℝ) ^ ((3 : ℝ) / 4) * D)) / (R -
        (|u + θ| * (L : ℝ) + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|)) ≤
      (C_N * (2 : ℝ) ^ ((3 : ℝ) / 4)) / M := by
    apply (div_le_div_iff₀ hR_pos hMpos).mpr
    have hnum : (0 : ℝ) ≤ C_N * (2 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    have hstep : M * D ≤ R - (|u + θ| * (L : ℝ) + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|) :=
      hMLD.trans hRL
    have hmul := mul_le_mul_of_nonneg_left hstep hnum
    convert hmul using 1; ring
  have hFy : ∀ y ∈ J, P.real (F y) ≤ Real.exp (-(L : ℝ)) := by
    intro y hyJ
    have hP_le : P.real (F y) ≤ Real.exp (|((y : ℝ) - (y_c : ℝ))| - d * (m : ℝ)) := by
      have hfb := hconn_bound s m y y_c
      simpa [hF_def, Int.cast_sub] using hfb
    exact hP_le.trans (Real.exp_le_exp.mpr (by linarith [hJdist y hyJ, hdm]))
  have hsumF : ∑ y ∈ J, P.real (F y) ≤ ((L : ℝ) + 1) * Real.exp (-(L : ℝ)) := by
    calc ∑ y ∈ J, P.real (F y) ≤ ∑ _y ∈ J, Real.exp (-(L : ℝ)) := Finset.sum_le_sum hFy
      _ = (J.card : ℝ) * Real.exp (-(L : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((L : ℝ) + 1) * Real.exp (-(L : ℝ)) :=
          mul_le_mul_of_nonneg_right hJcard (Real.exp_pos _).le
  have hML : M ≤ (L : ℝ) := by
    have hD1 : (1 : ℝ) ≤ D := hD
    nlinarith
  have hfail_le : ((L : ℝ) + 1) * Real.exp (-(L : ℝ)) ≤ 4 / M :=
    (add_one_mul_exp_neg_le hL).trans
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hMpos hML)
  have hPG_le : P.real G ≤ (C_N * (2 : ℝ) ^ ((3 : ℝ) / 4)) / M := by
    calc P.real G ≤ (∫ ω, |winAffineScore P N B u ν θ y_c
          (⟨(0, s + (m : Time)), bot_le⟩ : Window) ω| ∂P) / (R -
          (|u + θ| * (L : ℝ) + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|)) := hPG
      _ ≤ (C_N * ((2 : ℝ) ^ ((3 : ℝ) / 4) * D)) / (R -
          (|u + θ| * (L : ℝ) + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|)) :=
          div_le_div_of_nonneg_right hint_le hR_pos.le
      _ ≤ (C_N * (2 : ℝ) ^ ((3 : ℝ) / 4)) / M := hrat
  have hfin : P.real E ≤ (C_N * (2 : ℝ) ^ ((3 : ℝ) / 4) + 4) / M := by
    have hadd := add_le_add hPG_le (hsumF.trans hfail_le)
    have hsum_eq : (C_N * (2 : ℝ) ^ ((3 : ℝ) / 4)) / M + 4 / M =
        (C_N * (2 : ℝ) ^ ((3 : ℝ) / 4) + 4) / M := by ring
    linarith
  exact hfin

end AffineTails
end TetrominoDeposition.Speed
