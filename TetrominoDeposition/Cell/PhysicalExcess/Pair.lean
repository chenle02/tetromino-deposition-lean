/-
Le Chen. A single choice of ages works for the two tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Chain
public import TetrominoDeposition.Cell.PhysicalExcess.Interval
public import TetrominoDeposition.Cell.PhysicalExcess.Ready

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {v B : ℝ → ℝ} {h C η δ : ℝ} {s : Time} {K m R L : ℕ}

/-- The mean gaps select one pair of ages for any test that follows from
the prescribed overrun. R is the ratio of ages, m the number of pieces. -/
lemma select_pair (hm : MarkedClocks α P N M) (hB : PhysicalScaleProps v B)
    (hc : 0 < C) (hη : 0 < η) (hη' : η ≤ 1) (hn : 1 ≤ m) (hR : 1 ≤ R)
    (hl : 1 ≤ L) (hs : 1 ≤ (s:ℝ)) (hf : FlatInterval B s (R * (m^K*L)) η)
    (he : 2 * (δ / 8 + C / Real.sqrt m) + η ≤ δ) (hK : 2 * (1+C) < (K:ℝ)*(δ/8))
    (ok : Time → Prop)
    (hr : ∀ j, L ≤ j → j ≤ R * (m^K*L) →
      Ready P N M v B h C η (age s j) ∧
      ((∫ ω, max (tilted N M (v 0) h (B (age s j)) (age s j) 0 ω - 1) 0 ∂P) ≤ δ →
        ok (age s j))) :
    ∃ t u : Time, (s:ℝ) ≤ (u:ℝ) ∧ (t:ℝ) = (R:ℝ) * (u:ℝ) ∧
      1 / (R:ℝ) ≤ (B u)^2 / (B t)^2 ∧ (B u)^2 / (B t)^2 ≤ (1+η)/(R:ℝ) ∧
      ok t ∧ ok u := by
  let f (j : ℕ) := avg P N M v h (age s j)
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

end TetrominoDeposition.Cell.PhysicalExcess
