/- Le Chen. X3. Integrate the gain bound over the allowed price interval. -/
module

public import TetrominoDeposition.Sh.VacancyBounds.Price

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

lemma integral_bound (hr : Ranges D z) (hb : Balance D) (hp : PriceBounds D z a d) :
    price D z ≤ 16 * (localVariation D z)^2 := by
  let P := localVariation D z
  let H := 1 + 2*P
  let c := (D.A z).unbotD 0 - (D.B (z+1)).unbotD 0
  let I := Icc (c-H) (c+H)
  have hP : 2 ≤ P := (variation hr).1
  have hH : 0 ≤ H := by unfold H; linarith
  have hi : Integrable (I.indicator fun _ : ℝ => H) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have cmp (b : ℝ) : gain D z b ≤ I.indicator (fun _ : ℝ => H) b := by
    rcases le_or_gt (gain D z b) 0 with he|he
    · exact he.trans (indicator_nonneg (fun _ _ => hH) _)
    obtain ⟨_,h1,h2,_⟩ := hp.2 b he
    have hm : b ∈ I := by
      change |(D.A z).unbotD 0 - ((D.B (z+1)).unbotD 0 + b)| ≤ H at h2
      rw [abs_le] at h2
      unfold I c
      constructor <;> linarith
    rw [indicator_of_mem hm]
    exact h1
  calc
    price D z ≤ ∫ b : ℝ, I.indicator (fun _ => H) b :=
      integral_mono (hb.2.2.1 z).1 hi cmp
    _ = 2 * H^2 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    _ ≤ 16 * P^2 := by unfold H; nlinarith

lemma has_gain (hp : 0 < price D z) : ∃ b, 0 < gain D z b := by
  by_contra! h
  exact hp.not_ge (integral_nonpos h)

def Interval (D : Rows) (z : ℤ) : Prop :=
  ∃ l r : ℝ, l < r ∧ ∀ b ∈ Ioo l r, boundary D b z

lemma interval_of_split (hl : D.B z + ↑b ≤ D.A z)
    (hr : D.A (z+1) < D.B (z+1) + ↑b) (hu : D.A z ≠ ⊥) : Interval D z := by
  obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp
    (show D.B (z+1) ≠ ⊥ by intro he; simp [he] at hr)
  rw [← hw,← WithBot.coe_add] at hr
  have hex : ∃ l : ℝ, l < b ∧ ∀ p : ℝ, l < p → D.A (z+1) < ↑(w+p) := by
    cases e : D.A (z+1) with
    | bot => exact ⟨b-1,by linarith,fun _ _ => WithBot.bot_lt_coe _⟩
    | coe x =>
      rw [e,WithBot.coe_lt_coe] at hr
      exact ⟨x-w,by linarith,fun p h => WithBot.coe_lt_coe.mpr (by linarith)⟩
  obtain ⟨l,lt,hp⟩ := hex
  refine ⟨l,b,lt,fun p h => ⟨?_,?_⟩⟩
  · cases e : D.B z with
    | bot => rw [WithBot.bot_add]; exact bot_lt_iff_ne_bot.mpr hu
    | coe y =>
      rw [e] at hl
      exact (WithBot.add_lt_add_left WithBot.coe_ne_bot (WithBot.coe_lt_coe.mpr h.2)).trans_le hl
  · rw [← hw,← WithBot.coe_add]
    exact hp p h.1

end TetrominoDeposition.Sh.Vacancy.Bounds
