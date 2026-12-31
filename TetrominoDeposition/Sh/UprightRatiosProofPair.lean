/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Select both ages from one
finite chain. Adapted from Cell.PhysicalExcess modules Ready and Pair.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofJoin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Excess

open Cell Endgame Function Cell.PhysicalExcess Cell.PhysicalScaleRatio Gaussian
open scoped ENNReal

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean with the denominator linear in time. -/
def avg (P : Measure Ω) (N : Ω → Counts) (v : ℝ → ℝ)
    (h : ℝ) (t : Time) : ℝ :=
  ∫ ω, scaled N (v 0) h (kappa v h) t 0 ω ∂P

/-- Control required at a duration to telescope means and then test routes. -/
structure Ready (P : Measure Ω) (N : Ω → Counts)
    (v B : ℝ → ℝ) (h C η : ℝ) (t : Time) : Prop where
  time : 0 < (t:ℝ)
  gain : 0 < kappa v h
  norm : 0 < h * (B t)^2
  lower : h * (B t)^2 ≤ (t:ℝ) * kappa v h
  upper : (t:ℝ) * kappa v h ≤ (1+η) * (h * (B t)^2)
  mem : MemLp (scaled N (v 0) h (kappa v h) t 0) 2 P
  square : (∫ ω, scaled N (v 0) h (kappa v h) t 0 ω ^ 2 ∂P) ≤ C^2
  bounds : -C ≤ avg P N v h t ∧ avg P N v h t ≤ 1

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v B : ℝ → ℝ}
  {C h η δ : ℝ} {s t : Time} {m : ℕ}

lemma ready_step (hm : Clocks P N)
    (hc : 0 < C) (hη : 0 < η) (hη' : η ≤ 1) (hn : 1 ≤ m)
    (ht : (t:ℝ) = (m:ℝ) * (s:ℝ))
    (h₁ : Ready P N v B h C η s) (h₂ : Ready P N v B h C η t)
    (he : 2 * (δ / 8 + C / Real.sqrt m) + η ≤ δ) :
    0 ≤ avg P N v h t - avg P N v h s ∧
    (avg P N v h t - avg P N v h s ≤ δ / 8 →
      (∫ ω, max (tilted N (v 0) h (B t) t 0 ω - 1) 0 ∂P) ≤ δ) := by
  obtain ⟨hnn,hjoin⟩ := joined_overrun hm h₁.time h₁.gain hn ht hc h₁.mem h₁.square h₁.bounds.2
  refine ⟨hnn, fun hgap => ?_⟩
  refine (tilted_overrun hm hη hη' h₂.norm h₂.lower h₂.upper).trans ?_
  unfold avg at hgap
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (hjoin.trans (add_le_add hgap le_rfl)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl) he

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}
  {v B : ℝ → ℝ} {h C η δ : ℝ} {s : Time} {K m R L : ℕ}

/-- The mean gaps select one pair of ages for any test that follows from
the prescribed overrun. R is the ratio of ages, m the number of pieces. -/
lemma select_pair (hm : Clocks P N) (hB : PhysicalScaleProps v B)
    (hc : 0 < C) (hη : 0 < η) (hη' : η ≤ 1) (hn : 1 ≤ m) (hR : 1 ≤ R)
    (hl : 1 ≤ L) (hs : 1 ≤ (s:ℝ)) (hf : FlatInterval B s (R * (m^K*L)) η)
    (he : 2 * (δ / 8 + C / Real.sqrt m) + η ≤ δ) (hK : 2 * (1+C) < (K:ℝ)*(δ/8))
    (ok : Time → Prop)
    (hr : ∀ j, L ≤ j → j ≤ R * (m^K*L) →
      Ready P N v B h C η (age s j) ∧
      ((∫ ω, max (tilted N (v 0) h (B (age s j)) (age s j) 0 ω - 1) 0 ∂P) ≤ δ →
        ok (age s j))) :
    ∃ t u : Time, (s:ℝ) ≤ (u:ℝ) ∧ (t:ℝ) = (R:ℝ) * (u:ℝ) ∧
      1 / (R:ℝ) ≤ (B u)^2 / (B t)^2 ∧ (B u)^2 / (B t)^2 ≤ (1+η)/(R:ℝ) ∧
      ok t ∧ ok u := by
  let f (j : ℕ) := avg P N v h (age s j)
  have hm₁ (j : ℕ) : j ≤ m*j := le_mul_of_one_le_left (Nat.zero_le _) hn
  have step (j : ℕ) (hj : L ≤ j) (hu : m*j ≤ R*(m^K*L)) :
      0 ≤ f (m*j) - f j ∧ (f (m*j) - f j ≤ δ / 8 → ok (age s (m*j))) := by
    have h₁ := (hr j hj ((hm₁ j).trans hu)).1
    obtain ⟨h₂,hgo⟩ := hr (m*j) (hj.trans (hm₁ j)) hu
    obtain ⟨ha,hb⟩ := ready_step hm hc hη hη' hn (age_mul s m j) h₁ h₂ he
    exact ⟨ha, fun hg => hgo (hb hg)⟩
  obtain ⟨j,hj,hmax,ho,ho'⟩ := paired_step (f := f) (testAt := fun i => ok (age s i))
    hK hn hR (fun i hi hi' => (hr i hi hi').1.bounds) step
  have hx := age_ge s (hl.trans hj)
  have hxy := age_mono s (show j ≤ R*j from le_mul_of_one_le_left (Nat.zero_le _) hR)
  have htop := age_mono s hmax
  rw [age_coe s (R * (m^K*L))] at htop
  have hR' : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from hR)
  obtain ⟨hw,hw'⟩ := width_ratio hB le_rfl (zero_lt_one.trans_le (hs.trans hx))
    hxy hR' (age_mul s R j) (hf _ _ hx hxy htop)
  exact ⟨age s (R*j), age s j, hx, age_mul s R j, hw, hw', ho', ho⟩

end

end Excess

end TetrominoDeposition.Sh.Upright.Ratios
