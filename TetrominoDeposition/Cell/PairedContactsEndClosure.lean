/-
Le Chen. The near-end contribution to the paired contact count. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsEndTime

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition

universe u

namespace PairedEnd

/-- The two families, the price window and the time cutoff contribute
18 h^(1+P) (1+h)^p in front of the common estimate. -/
lemma cost {γ P C : ℝ} (hg : 0 < γ) (hp : 1 ≤ P) (hc : 1 ≤ C) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 1 ≤ h → ∀ T : ℝ, 0 ≤ T →
      let L := C * Real.exp (C * h^γ)
      ENNReal.ofReal ((3*h * (1+h)^p) * (T * ((1+L)+(1+L))) * (3*h^P)) ≤
        ENNReal.ofReal (K * T * Real.exp (K * h^γ)) := by
  let A := 18 + (1 + (p:ℝ) + P)
  have ha : 18 ≤ A := by unfold A; have := Nat.cast_nonneg (α := ℝ) p; linarith
  obtain ⟨K, hk, hK⟩ := FixedCount.good_cost (by linarith : 1 ≤ A)
    (le_rfl : (1:ℝ) ≤ 1) hc hg (le_refl γ)
  refine ⟨K, hk, fun h hh T ht => ?_⟩
  let L := C * Real.exp (C * h^γ)
  have hl : 0 ≤ L := by unfold L; positivity
  have g := hK h (ENNReal.ofReal L) hh (by rw [one_mul])
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hl,
    ← ENNReal.ofReal_mul (by positivity)] at g
  have hb := (ENNReal.le_ofReal_iff_toReal_le ENNReal.ofReal_ne_top (by positivity)).mp g
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  have hpw : h * (1+h)^p * h^P ≤ (1+h)^A := by
    calc h * (1+h)^p * h^P ≤ (1+h)^1 * (1+h)^p * (1+h)^P := by
          rw [pow_one]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
            (by positivity) (by positivity)
      _ = (1+h)^(1 + (p:ℝ) + P) := by
          rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_one,
            Real.rpow_natCast, pow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold A; linarith)
  have hE : 1 ≤ Real.exp (A * h^γ) := Real.one_le_exp_iff.mpr (by positivity)
  have he : 18 * (h * (1+h)^p * h^P) ≤ A * (1+h)^A * Real.exp (A * h^γ) :=
    (mul_le_mul ha hpw (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hE)
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (18 * (h * (1+h)^p * h^P) * (1+L)) * T := by dsimp only [L]; ring
    _ ≤ (K * Real.exp (K * h^γ)) * T :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right he (by positivity)).trans hb) ht
    _ = _ := by ring

end PairedEnd

theorem endContactsSupply : EndContactsSupply.{u} := by
  intro α _ hf
  obtain ⟨lam, P₀, hl, hl', hP₀, h⟩ := hf
  refine ⟨lam, P₀, hl, hl', hP₀, fun P hP => ?_⟩
  obtain ⟨C, hC⟩ := h P hP
  let B := fun p => max (C (p+2)) 1
  have hb (p : ℕ) : 1 ≤ B p := le_max_right _ _
  choose K _ hK using fun p => PairedEnd.cost (sub_pos.mpr hl') (hP₀.trans hP) (hb p) p
  refine ⟨K, fun Ω _ μ _ N M hc t _ n hn p x hx => ?_⟩
  have hbp := hb p
  refine le_trans ?_ (hK p x hx _ (scale_nonneg μ N M t n p))
  refine PairedEnd.end_le hc t n hn p hx P (by positivity) ?_
  intro s hs ht i
  refine (hC _ (by omega : 1 ≤ p+2) Ω μ N M hc t s hs i x hx ht).2.trans
    (ENNReal.ofReal_le_ofReal ?_)
  have he : C (p+2) ≤ B p := le_max_left _ _
  exact mul_le_mul he
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he (by positivity)))
    (Real.exp_nonneg _) (by linarith)

end TetrominoDeposition.Cell
