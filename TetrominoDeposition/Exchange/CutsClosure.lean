/-
Le Chen. L:tt-cuts and E:tt-count-tails for the physical family. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsTarget
public import TetrominoDeposition.Exchange.CutsMoments

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Exchange

/-- A real power is at most one plus a larger integer power. -/
lemma power_nat {x : ℝ≥0∞} {p : ℝ} {k : ℕ} (hp : 0 ≤ p) (hk : p ≤ k) : x^p ≤ 1+x^k := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_one h hp).trans le_self_add
  · rw [← ENNReal.rpow_natCast]
    exact (ENNReal.rpow_le_rpow_of_exponent_le h hk).trans le_add_self

/-- Integer moments give all moments. -/
lemma Family.countMoments_of_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Family Ω}
    (h : ∀ (D ε : ℝ) (k : ℕ), 1 ≤ D → 0 < ε → 0 < k → ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      ∫⁻ ω, s.count D ω ^ k ∂P ≤ ENNReal.ofReal (C*(n:ℝ)^ε)) : F.CountMoments P := by
  intro D p ε hD hp hε
  obtain ⟨C,hC,h⟩ := h D ε ⌈p⌉₊ hD hε (Nat.ceil_pos.mpr (by linarith))
  refine ⟨1+C,by linarith,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n h hn l hl
  have h1 : (1:ℝ) ≤ (n:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  calc _ ≤ ∫⁻ ω, 1+(F.sample n l).count D ω ^ ⌈p⌉₊ ∂P :=
        lintegral_mono fun ω => power_nat (by linarith) (Nat.le_ceil p)
    _ = 1+∫⁻ ω, (F.sample n l).count D ω ^ ⌈p⌉₊ ∂P := by
        rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul]
    _ ≤ ENNReal.ofReal 1+ENNReal.ofReal (C*(n:ℝ)^ε) :=
        add_le_add (by rw [ENNReal.ofReal_one]) (h l hl)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add zero_le_one (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- X03. -/
theorem cutsSupply.{u} : CutsSupply.{u} := by
  intro α _ Ω _ P _ N B hN h f Q v S hS hO hV hE ζ g η good hζ hζ' hη ha hb _ hg hG
  exact ⟨sizeTails hN.1 α hS hζ hη hb hg good,
    Family.countMoments_of_nat fun D ε k hD hε hk =>
      Moments.integer_moments hN hS hO hV hE hζ hζ' hη ha hb hg hG hD hε hk,
    Early.earlyCount α hS hO hζ hζ' hη ha hb hg hG⟩

end TetrominoDeposition.Exchange
