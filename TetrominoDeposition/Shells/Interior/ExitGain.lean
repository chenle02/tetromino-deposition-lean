/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import TetrominoDeposition.Shells.Diameter.PowerRatios

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ D d ε E t l : ℝ}

lemma exit_epsilon (hd : 0 < d) (hD : d < D) :
    ∃ ε : ℝ, ε ∈ Ioo (0:ℝ) (1/4) ∧
      ∀ e : ℝ, e ≤ 1 → (2*D+d)*e ≤ 2*D → (1+ε)*e ≤ 1-5*ε := by
  have hD' := hd.trans hD
  have hw : 0 < 2*D+d := by positivity
  let ε := d/(8*(2*D+d))
  have he : 0 < ε := by unfold ε; positivity
  have hp : ε*(2*D+d) = d/8 := by
    dsimp [ε]
    field_simp
  refine ⟨ε,⟨he,?_⟩,?_⟩
  · apply (mul_lt_mul_iff_left₀ hw).mp
    linarith
  intro e hu hv
  have he' : e ≤ 1-8*ε := by
    apply (mul_le_mul_iff_right₀ hw).mp
    linarith
  linarith [mul_le_mul_of_nonneg_left hu he.le]

lemma exit_gain (h : S.Physical v) (hf : F.Valid S v B₀)
    (hd : 0 < d) (he : 0 < ε) (hE : 0 < E) (hl : 0 < l) (ht : l ≤ t)
    (hb : 1 ≤ d*(S.B t/S.B l)) (hC : E*F.C ≤ ε*(d*(S.B t/S.B l)))
    (hlin : ∀ x, S.W l ≤ |x| → S.B l * (|x| / S.W l) / F.C ≤ F.Φ l x)
    {s x : ℝ} (hs : 0 ≤ s) (hsl : s ≤ l) (hx : d*S.W t ≤ |x|) :
    E*S.B t ≤ ε*F.Φ s x := by
  have h₁ := h.pos l hl
  have h₂ := h.pos t (hl.trans_le ht)
  have h₃ := zero_lt_one.trans_le hf.C_ge
  have hr : 1 ≤ S.B t / S.B l := (one_le_div h₁).mpr (h.mono hl (hl.trans_le ht) ht)
  have hw : S.W l ≤ |x| := by
    apply le_trans _ hx
    change S.B l ^ 2 ≤ d * S.B t ^ 2
    have hp := (le_div_iff₀ h₁).mp (by rwa [← mul_div_assoc] at hb : 1 ≤ d*S.B t/S.B l)
    have hq := (one_le_div h₁).mp hr
    rw [one_mul] at hp
    rw [sq,sq,← mul_assoc]
    exact mul_le_mul hp hq h₁.le (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((hlin x hw).trans (hf.decreasing s l x hs hsl)) he.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hx (power_width_pos h hl).le) h₁.le) h₃.le) he.le)
  change E*S.B t ≤ ε * (S.B l * (d * S.B t ^ 2 / S.B l ^ 2) / F.C)
  calc
    E*S.B t = (E*F.C) * (S.B t / F.C) := by field_simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hC (show 0 ≤ S.B t / F.C by positivity)).trans_eq ?_
      field_simp

end TetrominoDeposition.Shells.Interior
