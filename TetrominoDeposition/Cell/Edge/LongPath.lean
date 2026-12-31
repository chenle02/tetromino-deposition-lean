/-
Le Chen. The edge chord, module 4: chains of sites through equally spaced cuts, and the long
path of E:power-edge-long. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.Lists
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Cell.Stay
public import TetrominoDeposition.Cell.FirstWinner
public import TetrominoDeposition.Cell.CellTiltClosure
public import TetrominoDeposition.Cell.VelocityClosure

@[expose] public section
noncomputable section

open Finset
open scoped NNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical

variable {n : Counts} {b : Marks}

/-- The cut times j·t. -/
def cut (t : Time) (j : ℕ) : Time := (j : ℝ≥0) * t

lemma cut_mono (t : Time) {i j : ℕ} (h : i ≤ j) : cut t i ≤ cut t j := by
  unfold cut; gcongr

/-- The reward of a site chain p over the first k intervals of length t. -/
def chainSum (n : Counts) (b : Marks) (t : Time) (p : ℕ → ℤ) (k : ℕ) : WithBot ℤ :=
  ∑ j ∈ range k, passage n b (cut t j) (cut t (j + 1)) (p j) (p (j + 1))

lemma chainSum_succ (t : Time) (p : ℕ → ℤ) (k : ℕ) :
    chainSum n b t p (k + 1) =
      chainSum n b t p k + passage n b (cut t k) (cut t (k + 1)) (p k) (p (k + 1)) := by
  simp only [chainSum, sum_range_succ]

lemma chainSum_congr (t : Time) {p p' : ℕ → ℤ} {k : ℕ} (h : ∀ j ≤ k, p j = p' j) :
    chainSum n b t p k = chainSum n b t p' k :=
  Finset.sum_congr rfl fun j hj => by
    have := mem_range.mp hj; rw [h j (by omega), h (j + 1) (by omega)]

/-- Every chain earns at most the passage over the whole window. -/
lemma chain_le (hn : good n) (t : Time) (p : ℕ → ℤ) :
    ∀ k, chainSum n b t p k ≤ passage n b 0 (cut t k) (p 0) (p k)
  | 0 => by simp [chainSum, cut, passage_instant hn]
  | k + 1 => by
    rw [chainSum_succ]
    calc chainSum n b t p k + passage n b (cut t k) (cut t (k + 1)) (p k) (p (k + 1))
        ≤ passage n b 0 (cut t k) (p 0) (p k) +
            passage n b (cut t k) (cut t (k + 1)) (p k) (p (k + 1)) := by
          gcongr; exact chain_le hn t p k
      _ ≤ _ := join_bound hn (zero_le (a := cut t k)) (cut_mono t (Nat.le_succ k))

/-- An optimal chain exists whenever the passage is finite. -/
lemma chain_exists (hn : good n) (t : Time) :
    ∀ k (x y : ℤ), passage n b 0 (cut t k) x y ≠ ⊥ →
      ∃ p : ℕ → ℤ, p 0 = x ∧ p k = y ∧ chainSum n b t p k = passage n b 0 (cut t k) x y
  | 0, x, y, h => by
    have h0 : cut t 0 = 0 := by simp [cut]
    rw [h0, passage_instant hn] at h ⊢
    split_ifs at h with hxy
    · exact ⟨fun _ => x, rfl, hxy, by simp [chainSum, hxy]⟩
    · exact absurd rfl h
  | k + 1, x, y, h => by
    obtain ⟨⟨z, hz⟩, -⟩ := cut_max (b := b) (x := x) (y := y) hn (zero_le (a := cut t k))
      (cut_mono t (Nat.le_succ k))
    rw [← hz] at h
    have h1 : passage n b 0 (cut t k) x z ≠ ⊥ := fun e => h (by simp [e])
    have h2 : passage n b (cut t k) (cut t (k + 1)) z y ≠ ⊥ := fun e => h (by simp [e])
    obtain ⟨p', hp0, hpk, hps⟩ := chain_exists hn t k x z h1
    refine ⟨fun j => if j ≤ k then p' j else y, by simp [hp0], by simp, ?_⟩
    rw [chainSum_succ, chainSum_congr t (p' := p') (fun j hj => by simp [hj]), hps, ← hz]
    simp [hpk]

/-! ### The long path at one fixed slope -/

/-- The line score over k intervals is attained by a chain ending at the output 0:
its rewards sum to q and q + u·(start) is the line score. -/
lemma best_chain (hn : good n) (he : exactDepth n) (t : Time) (k : ℕ) (u : ℝ) :
    ∃ (p : ℕ → ℤ) (q : ℤ), p k = 0 ∧ chainSum n b t p k = ↑q ∧
      (q : ℝ) + u * p 0 = lineScore n b 0 (initialWindow (cut t k)) .output u := by
  obtain ⟨⟨⟨i, q⟩, hiq, hpay⟩, -⟩ := score_is_max (b := b) (z := 0)
    (w := initialWindow (cut t k)) (side := .output) (u := u) hn he
  simp only [choices, Set.mem_ofPred_eq, initialWindow, EndFixed.start, EndFixed.finish] at hiq
  have hne : passage n b 0 (cut t k) (0 + i) 0 ≠ ⊥ := by rw [hiq]; exact WithBot.coe_ne_bot
  obtain ⟨p, hp0, hpk, hps⟩ := chain_exists hn t k (0 + i) 0 hne
  refine ⟨p, q, hpk, hps.trans hiq, ?_⟩
  rw [← hpay, hp0]
  simp [pay, EndFixed.start, EndFixed.finish]

section Long

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The mean score per unit time tends to the velocity (`commonVelocity` via `cellTilt`). -/
lemma mean_tendsto (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (u : ℝ) :
    Tendsto (meanRatio P N (marks ∘ B) .output u 0) atTop
      (𝓝 (velocity P N (marks ∘ B) u)) := by
  have ht := (cellTilt.2.2 α hα)
  have hin := (ht.2 Ω P N B hc).1
  have hmass : 0 < (cellLaw α) {g | interacting g} := by
    have := ht.1
    have hpos : 0 < (cellLaw α).real {g | interacting g} := by rw [this]; exact hα
    exact (ENNReal.toReal_pos_iff.mp hpos).1
  exact ((commonVelocity (cellLaw α) hmass Ω P N (marks ∘ B) hin).2.1 .output u 0).2

lemma cut_tendsto {t : Time} (ht : 0 < t) : Tendsto (cut t) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const ht

/-- E:power-edge-long, the probabilistic half: at a fixed slope u and interval length t,
the score over k intervals falls below k t v(u) − 2 c₁ k with probability tending to zero. -/
theorem long_path (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (u : ℝ) {t : Time}
    (ht : 0 < t) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (fun k : ℕ => P.real {ω | scoreFromZero N (marks ∘ B) .output u 0 (cut t k) ω <
      (cut t k : ℝ) * velocity P N (marks ∘ B) u - 2 * c₁ * k}) atTop (𝓝 0) := by
  set V := velocity P N (marks ∘ B) u
  set D := gainBound α |u|
  have hD : 1 ≤ D := gainBound_ge α (abs_nonneg u)
  have htr : (0:ℝ) < t := ht
  set c₂ := min (c₁ ^ 2 / (1 + t)) c₁
  have hc₂ : 0 < c₂ := lt_min (by positivity) hc₁
  -- eventually the mean is within c₁ k of k t V
  have hev : ∀ᶠ k : ℕ in atTop, V - c₁ / t < meanRatio P N (marks ∘ B) .output u 0 (cut t k) :=
    ((mean_tendsto hc hα u).comp (cut_tendsto ht)).eventually
      (lt_mem_nhds (by linarith [div_pos hc₁ htr]))
  have hbound : ∀ᶠ k : ℕ in atTop, P.real {ω | scoreFromZero N (marks ∘ B) .output u 0 (cut t k) ω <
      (cut t k : ℝ) * V - 2 * c₁ * k} ≤ 2 * Real.exp (-(c₂ * k) / (4 * D ^ 2)) := by
    filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
    have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hcut : (cut t k : ℝ) = k * t := by simp [cut]
    have hcutpos : (0:ℝ) < cut t k := by rw [hcut]; positivity
    set m := ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 (cut t k) ω ∂P
    have hm : (cut t k : ℝ) * V - c₁ * k < m := by
      have : m = meanRatio P N (marks ∘ B) .output u 0 (cut t k) * (cut t k : ℝ) := by
        simp only [meanRatio, m]; field_simp
      rw [this]
      have h' := mul_lt_mul_of_pos_right hk hcutpos
      rw [hcut] at h' ⊢
      have : (V - c₁ / t) * (k * t) = k * t * V - c₁ * k := by field_simp
      linarith
    have hconc := scoreConcentration α hα |u| (abs_nonneg u) Ω P N B hc u le_rfl 0 (cut t k)
    dsimp only at hconc
    have htail := hconc.2 (c₁ * k) (by positivity)
    have hsub : {ω | scoreFromZero N (marks ∘ B) .output u 0 (cut t k) ω <
        (cut t k : ℝ) * V - 2 * c₁ * k} ⊆
        {ω | c₁ * k ≤ |scoreFromZero N (marks ∘ B) .output u 0 (cut t k) ω - m|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    refine (measureReal_mono hsub).trans (htail.trans ?_)
    gcongr
    -- min((c₁k)²/(1+kt), c₁k) ≥ c₂ k
    have h1 : c₁ ^ 2 / (1 + t) * k ≤ (c₁ * k) ^ 2 / (1 + (cut t k : ℝ)) := by
      rw [hcut, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (c₁ * k), mul_pos hc₁ hc₁]
    have h2 : c₂ * k ≤ min ((c₁ * k) ^ 2 / (1 + (cut t k : ℝ))) (c₁ * k) := by
      refine le_min ?_ ?_
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1
      · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith
  have hlim : Tendsto (fun k : ℕ => 2 * Real.exp (-(c₂ * k) / (4 * D ^ 2))) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (c₂ / (4 * D ^ 2)) * (k:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    simp only [Function.comp]; congr 2; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k => measureReal_nonneg) hbound

end Long

end TetrominoDeposition.Cell.Edge
