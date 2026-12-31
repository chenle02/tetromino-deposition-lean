/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/Cost.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.Cover
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Lift
public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountAbsorb

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t s : Time} {n d : ℕ} {a i : ℤ} {h : ℝ}

open Cell.FixedCount (budget fee)

private lemma polynomial {A h δ b : ℝ} (hA : 1 ≤ A) (hh : 1 ≤ h)
    (hb : Real.exp b ≤ A * Real.exp (A*h^δ)) :
    let d := budget A h
    ENNReal.ofReal (2*(d:ℝ)+1) + (d:ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (2*(d:ℝ)+1)) ≤
    ENNReal.ofReal (fee A h 1 * Real.exp (A*h^δ)) := by
  intro d
  have hpow := Real.one_le_rpow (by linarith : 1 ≤ 1+h) (zero_le_one.trans hA)
  have hd : 1 ≤ (d:ℝ) := (one_le_mul_of_one_le_of_one_le hA hpow).trans (Nat.le_ceil _)
  have he : 1 ≤ A * Real.exp (A*h^δ) :=
    one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp_iff.mpr (by positivity))
  rw [← ENNReal.ofReal_natCast d,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg d),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2*(d:ℝ)+1) * (A * Real.exp (A*h^δ)) +
        d * (A * Real.exp (A*h^δ) * (2*(d:ℝ)+1)) :=
      add_le_add (le_mul_of_one_le_right (by positivity) he) (by gcongr)
    _ = (2*(d:ℝ)+1) * (1+d) * A * Real.exp (A*h^δ) := by ring
    _ ≤ d * ((2*(d:ℝ)+1) * (1+d) * A * Real.exp (A*h^δ)) :=
      le_mul_of_one_le_left (by positivity) hd
    _ = _ := by unfold fee; simp only [pow_one,d]; ring

/-- The same coefficient absorbs the boundary band and the successful
redraws. Its exponential rate uses the saving of the slab construction. -/
lemma pay_cost {A δ : ℝ} (ha : 1 ≤ A) (hd : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ h b : ℝ, 1 ≤ h →
    Real.exp b ≤ A * Real.exp (A*h^δ) →
    let d := budget A h
    ENNReal.ofReal (2*(d:ℝ)+1) + (d:ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (2*(d:ℝ)+1)) ≤
      ENNReal.ofReal (L * Real.exp (L*h^δ)) := by
  obtain ⟨L,hL,step⟩ := change_cost 1 ha (le_refl (1:ℝ)) (le_refl (1:ℝ)) hd le_rfl
  refine ⟨max L 1,le_max_right _ _,fun h b hh hb => (polynomial ha hh hb).trans ?_⟩
  have ht := step h 0 hh bot_le
  rw [add_zero,mul_one] at ht
  refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (by positivity) (by positivity)

lemma cut_estimate (hc : Clocks μ N) (hs : 0 < s) (hst : s ≤ t)
    (hn : 1 ≤ n) (a : ℤ) {m : ℕ} {R ℓ : Time} {w V b ρ C om δ B c₀ J D c H L : ℝ}
    (hR : R = h.toNNReal + (m:Time)*ℓ) (hRs : R ≤ s)
    (hh : 296 ≤ h) (hℓ : h ≤ (ℓ:ℝ)) (hw : w+1 ≤ h)
    (hv : 0 ≤ V) (hb : 0 < b) (hb' : b ≤ 1/2) (hbig : 10^7*h ≤ b*ℓ)
    (ha : h + 3.001*b*ℓ ≤ H) (hd : 2*⌈700*(R:ℝ)⌉₊ + 1 ≤ d)
    (hd' : m*(2*⌈300*(R:ℝ)⌉₊+1) ≤ d)
    (hr : Refund μ N J D c om δ B c₀)
    (ht : ∀ i, IntegerContacts.Screen μ N m s R ℓ i h w V b ρ C om δ B c₀)
    (hL : ENNReal.ofReal (2*(d:ℝ)+1) + (d:ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp (1.2*ℓ*ρ)) * ENNReal.ofReal (2*(d:ℝ)+1)) ≤ ENNReal.ofReal L) :
    Gains.M t s n a h μ N ≤ ENNReal.ofReal L * μ {x | contact (N x) t s n a H} +
      ∑' j, loss J D c om h j * Gains.M t s n a (D*2^j) μ N := by
  obtain ⟨K,W,mK,mW,hK,hW⟩ := choices hst n a
  rw [Gains.M,Gains.count_sum hc hst]
  refine (tsum_le_tsum fun i => cover hc hs hst hn mW hK hW hR hRs hh hℓ hw hv hb hb'
    hbig ha hd hd' hr (ht i)).trans ?_
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine add_le_add ?_ ?_
  · refine (add_le_add (prize_sum hc hs hst mK n a H d) (mul_le_mul_right
      (mul_le_mul_right (prize_sum hc hs hst mW n a H d) _) _)).trans ?_
    rw [← mul_assoc (ENNReal.ofReal (Real.exp _)), ← mul_assoc (d:ℝ≥0∞), ← add_mul]
    exact mul_le_mul_left hL _
  · rw [tsum_comm]
    refine tsum_le_tsum fun j => ?_
    rw [Gains.M,Gains.count_sum hc hst,ENNReal.tsum_mul_left]
    exact le_rfl

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
