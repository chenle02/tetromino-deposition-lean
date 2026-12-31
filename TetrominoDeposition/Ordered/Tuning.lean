module

public import TetrominoDeposition.Ordered.Parameters
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n L H d ε η c M S D R C q θ γ : ℝ} {m b J : ℕ}

/-- Choose the local failure tolerance using only the lower bound on
the number of dyadic radii. -/
lemma tolerance (hl : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ n : ℝ, 1 ≤ n → ∀ m : ℕ,
      L * Real.log n ≤ m → (2*ε)^m ≤ n ^ (-19 : ℝ) := by
  let a := 19 / L
  have ha : 0 < a := by unfold a; positivity
  refine ⟨Real.exp (-a) / 2, by positivity, ?_, ?_⟩
  · have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
    linarith
  intro n hn m hm
  have h := mul_le_mul_of_nonneg_left hm ha.le
  have he : a * L = 19 := div_mul_cancel₀ _ hl.ne'
  rw [← mul_assoc, he] at h
  rw [show 2 * (Real.exp (-a)/2) = Real.exp (-a) by ring, ← Real.exp_mul_natCast,
    Real.rpow_def_of_pos (zero_lt_one.trans_le hn)]
  exact Real.exp_le_exp.mpr (by linarith)

lemma tuning (hl : 0 < L) (hh : 0 < H) (hb : 0 < b) (hC : 0 < C)
    (hq : 0 < q) (hd : 0 < d) :
    ∃ θ : ℝ, 1 < θ ∧ (θ-1)*(C/q) ≤ 1/2 ∧ (θ-1)*H ≤ d/4 ∧
    ∃ γ : ℝ, 0 < γ ∧ 4*γ ≤ d ∧ 4*γ * (4*b) ≤ (1-θ⁻¹)/4 * L := by
  let K := C/q
  have hk : 0 < K := div_pos hC hq
  let t := min ((1/2)/K) ((d/4)/H)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hθ : 1 < 1+t := by linarith
  let δ := (1 - (1+t)⁻¹)/4
  have hδ : 0 < δ := div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)) (by norm_num)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let g := min (d/4) (δ * L / (4*b) / 4)
  have hg : 0 < g := lt_min (by positivity) (by positivity)
  refine ⟨1+t, hθ, ?_, ?_, g, hg, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (le_div_iff₀ hk).mp (min_le_left _ _)
  · rw [add_sub_cancel_left]
    exact (le_div_iff₀ hh).mp (min_le_right _ _)
  · linarith [show g ≤ d/4 from min_le_left _ _]
  · apply (le_div_iff₀ (show (0:ℝ) < 4*b by positivity)).mp
    change 4*g ≤ δ * L / (4*b)
    linarith [show g ≤ δ * L / (4*b) / 4 from min_le_right _ _]

end TetrominoDeposition.Ordered
