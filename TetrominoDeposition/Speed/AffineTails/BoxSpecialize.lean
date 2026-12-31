/-
Le Chen. Unit (iii) AffineTails: a connection failure rate `d` chosen before
the model, and the box bound in `C_b / M` form with threshold `C_thr L`,
`L = ⌈M D⌉₊`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.BoxBound
public import TetrominoDeposition.Cell.TrialLaw
public import TetrominoDeposition.Cell.TrialRate
public import TetrominoDeposition.Graphical.Construction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

universe v

/-- Connection failure bound with rate `d` chosen before the model. Proof follows
`connection_bound` and `chance_bound`, taking `g` from `interacting_atom` and
positivity of `trialProb` on a canonical realization. -/
lemma connectionBound_uniform {α : unitInterval} (hα : 0 < (α : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ (S : Type v) [MeasurableSpace S] (P : Measure S)
      [IsProbabilityMeasure P] (N : S → Counts) (B : S → Bits) (_h : MarkedClocks α P N B),
      ∀ (a : Time) (m : ℕ) (x y : ℤ),
        P.real {ω | passage (N ω) (marks (B ω)) a (a + (m : Time)) x y <
          (0 : WithBot ℤ)} ≤ Real.exp (|((x - y : ℤ) : ℝ)| - d * (m : ℝ)) := by
  have hμ : 0 < (cellLaw α) {g | interacting g} := cell_interacts hα
  obtain ⟨g, hg, hp⟩ := interacting_atom hμ
  have hgc := graphicalConstruction.{v}
  unfold GraphicalConstruction at hgc
  obtain ⟨S₀, _, P₀, hP₀, N₀, B₀, hIn₀⟩ := hgc.2.1 (cellLaw α) (cellLaw_probability α)
  have hp' := trial_bounds (μ := cellLaw α) hIn₀ hp
  obtain ⟨d, hd, he⟩ := trial_rate hp'.1 hp'.2
  refine ⟨d, hd, ?_⟩
  intro S _ P _ N B h a m x y
  have hIn := cell_inputs h
  have hch : ∀ (m : ℕ) (x y : ℤ), chance P N (marks ∘ B) m x y ≤
      Real.exp (|((x - y : ℤ) : ℝ)| - d * (m : ℝ)) := by
    intro m
    induction m with
    | zero =>
        intro x y
        have hl : chance P N (marks ∘ B) 0 x y ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        exact hl.trans (Real.one_le_exp_iff.mpr (by simp))
    | succ m ih =>
        intro x y
        by_cases eq : x = y
        · subst y
          exact (stay_free hIn m.succ x).trans (Real.exp_pos _).le
        obtain ⟨i, z, hs, had⟩ := move_anchor hg _ _ eq
        refine (missed_step hIn hs m y).trans ?_
        rw [← advance_decay he had m]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih z y) hp'.1.le)
          (mul_le_mul_of_nonneg_left (ih x y) (sub_nonneg.mpr hp'.2))
  have hgoal := hch m x y
  have hmiss := miss_law (B := marks ∘ B) hIn a m x y
  simp only [Function.comp_apply] at hmiss hgoal
  rw [hmiss]
  exact hgoal

/-- Absolute drift `|g + ν θ|` bounded by a model-independent constant. -/
lemma abs_drift_le {α : unitInterval} (hα : 0 < (α : ℝ)) {S : Type*}
    [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B)
    (u ν hfrac θ : ℝ) (hθ : |θ| ≤ hfrac) :
    |velocity P N (marks ∘ B) u + ν * θ| ≤
      96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac := by
  have hv_spec := (commonVelocity (cellLaw α) (cell_interacts hα) S P N (marks ∘ B) (cell_inputs h)).2.2.2.2 u
  have hv1 : |velocity P N (marks ∘ B) u| ≤ 96 * Real.exp 1 * (1 + |u|) := by
    rw [abs_of_pos (lt_of_lt_of_le one_pos hv_spec.1)]
    exact hv_spec.2
  have hvt : |ν * θ| ≤ |ν| * hfrac := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hθ (abs_nonneg ν)
  have hadd := abs_add_le (velocity P N (marks ∘ B) u) (ν * θ)
  linarith

/-- Box bound with fixed `κ, C_b, C_thr` before models and threshold `C_thr * L`. -/
lemma box_bound_ratio {α : unitInterval} (hα : 0 < (α : ℝ))
    (C_N : ℝ) (hC_N : 0 < C_N) (u ν hfrac θ : ℝ)
    (hfrac_pos : 0 < hfrac) (hθ : |θ| ≤ hfrac) :
    ∃ (κ : ℕ) (C_b C_thr : ℝ), (1 : ℕ) ≤ κ ∧ 0 < C_b ∧ 0 < C_thr ∧
      ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Bits) (_h : MarkedClocks α P N B) (_hd : NearbySpec.{v} C_N),
        (∀ θ' : ℝ, |θ'| ≤ hfrac → velocity P N (marks ∘ B) (u + θ') =
          velocity P N (marks ∘ B) u + ν * θ') →
        ∀ {M T D : ℝ} {L : ℕ} {s : Time} {J : Finset ℤ} {y_c : ℤ}
          (_hM : (1 : ℝ) ≤ M) (_hT : 1 ≤ T) (_hD : 1 ≤ D)
          (_hD_eq : D = horizonScale (affineMean P N B u) T)
          (_hL : M * D ≤ (L : ℝ)) (_hLub : (L : ℝ) < M * D + 1)
          (_hJcard : (J.card : ℝ) ≤ (L : ℝ) + 1)
          (_hJdist : ∀ y ∈ J, |((y : ℝ) - (y_c : ℝ))| ≤ (L : ℝ))
          (_hhor : (s : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T),
          P.real {ω | ∃ y ∈ J, C_thr * (L : ℝ) < affineScore P N B u ν θ y s ω} ≤
            C_b / M := by
  obtain ⟨d, hd_pos, hconn⟩ := connectionBound_uniform.{v} hα
  obtain ⟨κ₀, hκ₀⟩ := exists_nat_ge (2 / d)
  have hκ1 : (1 : ℕ) ≤ max κ₀ 1 := Nat.le_max_right _ _
  have hκge' : (2 / d : ℝ) ≤ ((max κ₀ 1 : ℕ) : ℝ) := by
    have hle : (κ₀ : ℝ) ≤ ((max κ₀ 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_left κ₀ 1
    exact hκ₀.trans hle
  have hdpos : (0 : ℝ) < d := hd_pos
  refine ⟨max κ₀ 1, C_N * (2 : ℝ) ^ ((3 : ℝ) / 4) + 4,
    2 * (|u + θ| + ((max κ₀ 1 : ℕ) : ℝ) * (96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac) + 1), ?_, ?_, ?_, ?_⟩
  · exact hκ1
  · have hp : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    nlinarith
  · have hκ1R : (1 : ℝ) ≤ ((max κ₀ 1 : ℕ) : ℝ) := by exact_mod_cast hκ1
    have hV : (0 : ℝ) ≤ 96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac := by
      have h1 : (0 : ℝ) ≤ 96 * Real.exp 1 * (1 + |u|) := by positivity
      have h2 : (0 : ℝ) ≤ |ν| * hfrac := mul_nonneg (abs_nonneg ν) hfrac_pos.le
      linarith
    have hp : (0 : ℝ) < |u + θ| + ((max κ₀ 1 : ℕ) : ℝ) * (96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac) + 1 := by
      have hmul : (0 : ℝ) ≤ ((max κ₀ 1 : ℕ) : ℝ) * (96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac) := by
        exact mul_nonneg (by linarith) hV
      have habs := abs_nonneg (u + θ)
      linarith
    exact mul_pos (by norm_num) hp
  · intro S _ P _ N B h hd hvel M T D L s J y_c hM hT hD hD_eq hL hLub hJcard hJdist hhor
    generalize hk : max κ₀ 1 = κ at *
    have hκ1R : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ1
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by nlinarith
    have hLpos : (0 : ℝ) ≤ (L : ℝ) := by linarith
    have hκR : (0 : ℝ) ≤ (κ : ℝ) := by positivity
    have hdr := abs_drift_le hα h u ν hfrac θ hθ
    have hLoss_le : (|u + θ| * (L : ℝ) + ((κ * L : ℕ) : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|) ≤
        (|u + θ| + (κ : ℝ) * (96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac)) * (L : ℝ) := by
      rw [Nat.cast_mul]
      have hm : (0 : ℝ) ≤ (κ : ℝ) * (L : ℝ) := mul_nonneg hκR hLpos
      have h1 : (κ : ℝ) * (L : ℝ) * |velocity P N (marks ∘ B) u + ν * θ| ≤
          (κ : ℝ) * (L : ℝ) * (96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac) :=
        mul_le_mul_of_nonneg_left hdr hm
      nlinarith
    have hV : (0 : ℝ) ≤ 96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac := by
      have h1 : (0 : ℝ) ≤ 96 * Real.exp 1 * (1 + |u|) := by positivity
      have h2 : (0 : ℝ) ≤ |ν| * hfrac := mul_nonneg (abs_nonneg ν) hfrac_pos.le
      linarith
    have hmul : (0 : ℝ) ≤ (κ : ℝ) * (96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac) := mul_nonneg hκR hV
    have hX : (0 : ℝ) ≤ |u + θ| + (κ : ℝ) * (96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac) := by
      apply add_nonneg (abs_nonneg _)
      exact hmul
    have hRL : (L : ℝ) ≤ (2 * (|u + θ| + (κ : ℝ) *
          (96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac) + 1)) * (L : ℝ) -
        (|u + θ| * (L : ℝ) + ((κ * L : ℕ) : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|) := by
      nlinarith [mul_nonneg hX hLpos, hLoss_le]
    have hdm : 2 * (L : ℝ) ≤ d * ((κ * L : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have hkd : (2 : ℝ) ≤ (κ : ℝ) * d := (div_le_iff₀ hdpos).mp hκge'
      have h1 := mul_le_mul_of_nonneg_right hkd hLpos
      nlinarith
    have hhor' : (s : ℝ) + ((κ * L : ℕ) : ℝ) ≤ 2 * T := by
      rw [Nat.cast_mul]
      exact hhor
    have hbb := box_bound_free hα h C_N hd hC_N hfrac_pos hvel hθ d hdpos (hconn S P N B h) hT hD hD_eq
      (m := κ * L) (L := L) (M := M) (R := (2 * (|u + θ| + (κ : ℝ) *
        (96 * Real.exp 1 * (1 + |u|) + |ν| * hfrac) + 1)) * (L : ℝ)) (J := J) (y_c := y_c)
      hM hL1 hL hRL hdm hJcard hJdist hhor'
    exact hbb

end AffineTails
end TetrominoDeposition.Speed
