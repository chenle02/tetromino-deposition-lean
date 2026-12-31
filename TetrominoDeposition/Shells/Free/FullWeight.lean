/-
Le Chen. Exponential comparison on the event of the two connections. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.FullScale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {s a C τ Z : ℝ} {z i j : ℤ} {p : History} {X : AxisZ}

def Penalized (S : Scales) (v a s : ℝ) (z i : ℤ) (X : AxisZ) (Z : ℝ) : Prop :=
  0 ≤ Z ∧ ∀ w, Diameter.panel (a-s) (3*s) X w →
    w.start = anchor S s z i →
    |(w.displacement:ℝ)| / (2*S.W (3*s)) - Z ≤ w.cost v / S.B (3*s)

def prefactor (τ C : ℝ) (i j : ℤ) := Real.exp (τ*C) * Real.exp (-(τ/12) * |(i:ℝ)-j|)

lemma full_weight (h : S.Physical v) (hs : S.t₀ ≤ s) (ht : 0 < τ)
    (hc : Cutting X) (hf : Bridges S (v 0) C a s z i j X)
    (hz : Penalized S (v 0) a s z i X Z) (hp : Candidate S a s z i j X p) :
    weight S (v 0) (τ/2) s p ≤ ENNReal.ofReal (prefactor τ C i j * Real.exp (τ*Z)) := by
  obtain ⟨w,hw,hi,hj,he⟩ := extend_candidate hc hf hp
  have hpen := le_trans (sub_le_sub (triple_penalty h hs hi hj) (le_refl Z)) (hz.2 w hw hi)
  obtain ⟨h₁,h₂,_⟩ := triple_scale h hs
  have hb := h.pos s (zero_lt_one.trans_le (h.t₀_ge.trans hs))
  have hv := triple_bound (abs_nonneg _) hz.1 hb h₁ h₂ hpen he
  unfold weight prefactor
  rw [← Real.exp_add,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hv ht.le]

lemma penalized_of_bin (h : S.Physical v) (hs : 0 < s)
    (hz : 0 ≤ Z)
    (hpen : ∀ w, Diameter.panel (a-s) (3*s) X w →
      (w.start:ℝ) ∈ Ico (anchor S s z i : ℝ) (anchor S s z i + S.W (3*s)) →
      |(w.displacement:ℝ)| / (2*S.W (3*s)) - Z ≤ w.cost (v 0) / S.B (3*s)) :
    Penalized S (v 0) a s z i X Z := by
  refine ⟨hz,fun w hw hi => hpen w hw ?_⟩
  rw [hi]
  exact ⟨le_rfl,lt_add_of_pos_right _ (Diameter.power_width_pos h (by positivity))⟩

end TetrominoDeposition.Shells.Free
