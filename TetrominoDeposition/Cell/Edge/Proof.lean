/-
Le Chen. The edge chord, module 13: the closing (Book, Chapter 14).

(1) `mad_le`: E|f_T(0) − E f_T(0)| ≤ 2 E|f_T(0) − T v| ≤ 2 (E X_T + E Y_T) ≤ 8 M_T, each mean
by `tail_split` with c = 1 against E X_T^80, E Y_T^80 ≤ M_T^80 (`pnorm_le_Mr`) (`mean_two`).
(2) `no_edge`: under E:power-edge, K(T) ≤ K (`K_bounded`), so L_T ≤ 8 K T^{1/16}; with
log(2 + T) ≤ 8 T^{1/4} (`Real.log_le_rpow_div`), the bound c T ≤ L_T^4 log(2 + T)^2 of
`spatialLog` gives c T^{1/4} ≤ 64 (8K)^4, false for T ≥ (64 (8K)^4 / c + 1)^4.
(3) `strict_film`: equality of the chord at z forces the edge profile (`edge_profile`, with
`cell_convex`, the Lipschitz clause of `cellReach`, `cell_even`), which `no_edge` excludes.
(4) `edgeChord`: if some Film law satisfies MarkedClocks at α, its strict chord gives ω (`margin`),
chosen from α, z and that law before Ω; every clock family has the same velocity
(`velocity_model`). Otherwise no clock family exists at α (`build_model`) and ω = 1/2 is vacuous.
-/
module

public import TetrominoDeposition.Cell.Edge.Moments
public import TetrominoDeposition.Cell.Edge.Reduction
public import TetrominoDeposition.Cell.SpatialLogClosure
public import TetrominoDeposition.Cell.ReachClosure
public import TetrominoDeposition.Cell.EvenVelocity
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge
open Graphical Chord

universe v

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- E W ≤ 2 M from E |W|^80 ≤ M^80 (`tail_split` with c = 1). -/
lemma mean_two {W : Film → ℝ} (h0 : ∀ f, 0 ≤ W f) (hm : AEMeasurable W ρ)
    (hi : Integrable (fun f => |W f| ^ pe) ρ) {M : ℝ} (hM : 0 < M)
    (h : ∫ f, |W f| ^ pe ∂ρ ≤ M ^ pe) : Integrable W ρ ∧ ∫ f, W f ∂ρ ≤ 2 * M := by
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = M ^ pe := ⟨_, rfl⟩
  have hQ : 0 < Q := by rw [hQd]; positivity
  rw [← hQd] at h
  obtain ⟨I, hId⟩ : ∃ I, I = ∫ f, |W f| ^ pe ∂ρ := ⟨_, rfl⟩
  rw [← hId] at h
  have hg : Integrable (fun f => M + M * (|W f| ^ pe / Q)) ρ :=
    (integrable_const M).add ((hi.div_const _).const_mul M)
  have hle : ∀ f, W f ≤ M + M * (|W f| ^ pe / Q) := fun f => by
    calc W f ≤ 1 * M + M / 1 ^ 79 * (W f / M) ^ pe := tail_split (h0 f) hM le_rfl
      _ = M + M * (|W f| ^ pe / Q) := by rw [abs_of_nonneg (h0 f), div_pow, hQd]; ring
  have hW : Integrable W ρ := hg.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun f => by rw [Real.norm_of_nonneg (h0 f)]; exact hle f)
  refine ⟨hW, ?_⟩
  have h1 : I / Q ≤ 1 := (div_le_one hQ).mpr h
  calc ∫ f, W f ∂ρ ≤ ∫ f, (M + M * (|W f| ^ pe / Q)) ∂ρ :=
        integral_mono hW hg hle
    _ = M + M * (I / Q) := by
        rw [integral_add (integrable_const M) ((hi.div_const _).const_mul M),
          integral_const_mul, integral_div, hId]; simp
    _ ≤ M + M * 1 := by gcongr
    _ = 2 * M := by ring

/-- Module 13. Centring at the mean: L_T ≤ 8 M_T. -/
lemma mad_le (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : Time}
    (h1 : 1 ≤ (T:ℝ)) :
    Competition.scoreMAD ρ frames flags T 0 ≤
      8 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T T := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  rw [← hV]
  obtain ⟨M, hMd⟩ : ∃ M, M = Mr ρ frames flags V T T := ⟨_, rfl⟩
  rw [← hMd]
  have hM : 0 < M := by rw [hMd, hV]; exact Mr_pos' T (by linarith)
  have hp := pnorm_le_Mr hcρ hα (t := (T:ℝ)) h1 le_rfl
  rw [Real.toNNReal_coe, ← hV, ← hMd] at hp
  have hXi := Xr_pow_int hcρ hα T
  have hYi := Yr_pow_int hcρ hα T
  rw [← hV] at hXi hYi
  obtain ⟨hX, hXm⟩ := mean_two (fun f => Xr_nonneg V T f) (Xr_aemeas hcρ V T) hXi hM
    (moment_le_of_pnorm_le hp.1)
  obtain ⟨hY, hYm⟩ := mean_two (fun f => Yr_nonneg V T f) (Yr_aemeas hcρ V T) hYi hM
    (moment_le_of_pnorm_le hp.2)
  -- |f_T(0) − T v| ≤ X_T + Y_T
  have hZb : ∀ f, |flat frames flags T 0 f - T * V| ≤
      Xr frames flags V T f + Yr frames flags V T f := fun f => by
    have hx : flat frames flags T 0 f - T * V ≤ Xr frames flags V T f :=
      le_trans (le_max_left _ 0) (Finset.le_sup'
        (fun y => max (flat frames flags T y f - T * V) 0) (zero_mem_sites T))
    have hy : T * V - flat frames flags T 0 f ≤ Yr frames flags V T f := le_max_left _ _
    rw [abs_le]
    constructor <;> linarith [Xr_nonneg (N := frames) (B := flags) V T f,
      Yr_nonneg (N := frames) (B := flags) V T f]
  have hZ : Integrable (fun f => flat frames flags T 0 f - T * V) ρ :=
    (hX.add hY).mono' ((flat_aemeas hcρ T 0).sub aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun f => by rw [Real.norm_eq_abs]; exact hZb f)
  have hF : Integrable (flat frames flags T 0) ρ :=
    (hZ.add (integrable_const ((T:ℝ) * V))).congr (ae_of_all _ fun f => by simp)
  have hZ1 : ∫ f, |flat frames flags T 0 f - T * V| ∂ρ ≤ 4 * M := by
    calc ∫ f, |flat frames flags T 0 f - T * V| ∂ρ
        ≤ ∫ f, (Xr frames flags V T f + Yr frames flags V T f) ∂ρ :=
          integral_mono hZ.abs (hX.add hY) hZb
      _ = ∫ f, Xr frames flags V T f ∂ρ + ∫ f, Yr frames flags V T f ∂ρ := integral_add hX hY
      _ ≤ 2 * M + 2 * M := add_le_add hXm hYm
      _ = 4 * M := by ring
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ g, flat frames flags T 0 g ∂ρ := ⟨_, rfl⟩
  have hcZ : |(T:ℝ) * V - c| ≤ ∫ f, |flat frames flags T 0 f - T * V| ∂ρ := by
    have e : (T:ℝ) * V - c = ∫ f, ((T:ℝ) * V - flat frames flags T 0 f) ∂ρ := by
      rw [integral_sub (integrable_const _) hF, hc]; simp
    rw [e]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    exact integral_congr_ae (ae_of_all _ fun f => by simp only; rw [abs_sub_comm])
  show ∫ f, |flat frames flags T 0 f - ∫ g, flat frames flags T 0 g ∂ρ| ∂ρ ≤ 8 * M
  rw [← hc]
  calc ∫ f, |flat frames flags T 0 f - c| ∂ρ
      ≤ ∫ f, (|flat frames flags T 0 f - T * V| + |(T:ℝ) * V - c|) ∂ρ := by
        refine integral_mono (hF.sub (integrable_const c)).abs
          (hZ.abs.add (integrable_const _)) fun f => ?_
        calc |flat frames flags T 0 f - c|
            = |(flat frames flags T 0 f - T * V) + ((T:ℝ) * V - c)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
    _ = ∫ f, |flat frames flags T 0 f - T * V| ∂ρ + |(T:ℝ) * V - c| := by
        rw [integral_add hZ.abs (integrable_const _)]; simp
    _ ≤ 4 * M + 4 * M := add_le_add hZ1 (hcZ.trans hZ1)
    _ = 8 * M := by ring

/-- Module 13. E:power-edge is impossible at every positive fraction. -/
theorem no_edge (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) :
    ¬ ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u| := by
  intro hedge
  obtain ⟨K, hK⟩ := K_bounded hcρ hα hedge
  obtain ⟨c, d, t₀, hc, -, ht₀, hlog⟩ := spatialLog.{0} α hα
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = max K 1 := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK']; exact le_trans zero_le_one (le_max_right _ _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 64 * (8 * K') ^ 4 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨T, hTd⟩ : ∃ T : Time, T = (max t₀ (max 2 ((A / c + 1) ^ 4))).toNNReal := ⟨_, rfl⟩
  have hTc : (T:ℝ) = max t₀ (max 2 ((A / c + 1) ^ 4)) := by
    rw [hTd]; exact Real.coe_toNNReal _ (le_trans (by norm_num) (le_trans (le_max_left _ _)
      (le_max_right _ _)))
  have hT0 : t₀ ≤ (T:ℝ) := by rw [hTc]; exact le_max_left _ _
  have hT2 : (2:ℝ) ≤ T := by rw [hTc]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hTA : (A / c + 1) ^ 4 ≤ (T:ℝ) := by
    rw [hTc]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hTpos : (0:ℝ) < T := by linarith
  have hL := (hlog Film ρ frames flags hcρ T hT0 0).1
  -- L ≤ 8 K' T^{1/16}
  obtain ⟨L, hLd⟩ : ∃ L, L = Competition.scoreMAD ρ frames flags T 0 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hLd]; exact integral_nonneg fun _ => abs_nonneg _
  have hLM : L ≤ 8 * (K' * (T:ℝ) ^ ae) := by
    rw [hLd]
    refine (mad_le hcρ hα (by linarith)).trans ?_
    unfold Mr
    have hKT : Kh ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T ≤ K' :=
      le_trans (hK T) (by rw [hK']; exact le_max_left _ _)
    gcongr
  -- u = T^{1/4}
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = (T:ℝ) ^ ((1:ℝ) / 4) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hud]; exact Real.rpow_pos_of_pos hTpos _
  have hu4 : u ^ 4 = T := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; norm_num
  have hu16 : ((T:ℝ) ^ ae) ^ 4 = u := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; norm_num [ae]
  have huA : A / c + 1 ≤ u := by
    have hx : 0 ≤ A / c + 1 := by positivity
    have h := Real.rpow_le_rpow (by positivity) hTA (show (0:ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx] at h
    rw [hud]; norm_num at h ⊢; exact h
  -- log(2 + T) ≤ 8 u
  have hlg : Real.log (2 + T) ≤ 8 * u := by
    have h := Real.log_le_rpow_div (x := 2 + (T:ℝ)) (by positivity)
      (show (0:ℝ) < 1 / 4 by norm_num)
    have h2 : (2 + (T:ℝ)) ^ ((1:ℝ) / 4) ≤ (2 * T) ^ ((1:ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (2 * (T:ℝ)) ^ ((1:ℝ) / 4) = (2:ℝ) ^ ((1:ℝ) / 4) * u := by
      rw [hud, Real.mul_rpow (by norm_num) hTpos.le]
    have h4 : (2:ℝ) ^ ((1:ℝ) / 4) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show (1:ℝ) / 4 ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h5 : (2:ℝ) ^ ((1:ℝ) / 4) * u ≤ 2 * u := mul_le_mul_of_nonneg_right h4 hu0.le
    have e : (2 + (T:ℝ)) ^ ((1:ℝ) / 4) / (1 / 4) = 4 * (2 + (T:ℝ)) ^ ((1:ℝ) / 4) := by ring
    rw [e] at h
    linarith
  have hlg0 : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
  have hL4 : L ^ 4 ≤ (8 * K') ^ 4 * u := by
    calc L ^ 4 ≤ (8 * (K' * (T:ℝ) ^ ae)) ^ 4 := pow_le_pow_left₀ hL0 hLM 4
      _ = (8 * K') ^ 4 * ((T:ℝ) ^ ae) ^ 4 := by ring
      _ = (8 * K') ^ 4 * u := by rw [hu16]
  have hl2 : Real.log (2 + T) ^ 2 ≤ (8 * u) ^ 2 := pow_le_pow_left₀ hlg0 hlg 2
  have hmain : u ^ 3 * (c * u) ≤ u ^ 3 * A := by
    calc u ^ 3 * (c * u) = c * u ^ 4 := by ring
      _ = c * T := by rw [hu4]
      _ ≤ L ^ 4 * Real.log (2 + T) ^ 2 := by rw [hLd]; exact hL
      _ ≤ ((8 * K') ^ 4 * u) * (8 * u) ^ 2 :=
          mul_le_mul hL4 hl2 (by positivity) (by positivity)
      _ = u ^ 3 * A := by rw [hA]; ring
  have hcu : c * u ≤ A := le_of_mul_le_mul_left hmain (by positivity)
  have hcu2 : c * (A / c + 1) ≤ c * u := mul_le_mul_of_nonneg_left huA hc.le
  have e : c * (A / c + 1) = A + c := by field_simp
  linarith

/-- Module 13. The strict chord for the Film law. -/
theorem strict_film (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {z : ℝ}
    (hz : 0 < z) :
    velocity ρ frames (marks ∘ flags) z - velocity ρ frames (marks ∘ flags) 0 < α * z := by
  by_contra hne
  have he : (α:ℝ) * z ≤ velocity ρ frames (marks ∘ flags) z -
      velocity ρ frames (marks ∘ flags) 0 := not_lt.mp hne
  have hl := (cellReach.{0}.2 α hα Film ρ frames flags hcρ).2.1
  exact no_edge hcρ hα (edge_profile (cell_convex hcρ) hl (fun u => cell_even hcρ u) hz he)

/-- Module 13. The statement (Cell/EdgeChordTarget.lean). -/
theorem edgeChord : EdgeChord.{v} := by
  intro α hα z hz
  have hα' : 0 < (α:ℝ) := hα
  by_cases hex : ∃ (ρ : Measure Film) (_ : IsProbabilityMeasure ρ), MarkedClocks α ρ frames flags
  · -- ω from α, z and the Film law, before Ω
    obtain ⟨ρ, hρP, hρ⟩ := hex
    obtain ⟨ω, h0, h1, hω⟩ := margin hα' hz (strict_film hρ hα' hz)
    refine ⟨ω, h0, h1, fun Ω _ P _ N M hc => ?_⟩
    show velocity P N (marks ∘ M) z - velocity P N (marks ∘ M) 0 ≤ (α:ℝ) * (1 - ω) * z
    rw [velocity_model hc hρ]
    exact hω
  · refine ⟨1 / 2, by norm_num, by norm_num, fun Ω _ P _ N M hc => ?_⟩
    obtain ⟨ρ, hρP, hρ, -⟩ := build_model hc
    exact absurd ⟨ρ, hρP, hρ⟩ hex

end TetrominoDeposition.Cell.Edge
