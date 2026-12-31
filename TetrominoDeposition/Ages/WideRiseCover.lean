/-
Le Chen. Sum the squared maxima over a deterministic cover. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.WideRiseLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r w b : ℝ} {m : ℕ}

/-- No independence of the translated maxima is needed. -/
lemma rise_sq_cover (h : LineInput.{v}) (hw : 0 ≤ w) (x : ℕ → ℤ)
    (hc : ∀ y : ℤ, |(y:ℝ)| ≤ w → ∃ k ∈ Finset.range m,
      ∃ z : ℤ, |(z:ℝ)| ≤ b ∧ y = z + x k)
    (hi : Integrable (fun ω => (X.rise u r b ω)^2) X.law) :
    Integrable (fun ω => (X.rise u r w ω)^2) X.law ∧
      (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ m * (∫ ω, (X.rise u r b ω)^2 ∂X.law) := by
  let Y (k : ℕ) (ω : Ω) := (X.riseAt u r b (x k) ω)^2
  have hl (k : ℕ) : IdentDistrib (Y k) (fun ω => (X.rise u r b ω)^2) X.law X.law :=
    (X.riseAt_law h u r b (x k)).sq
  have hy (k) (_ : k ∈ Finset.range m) : Integrable (Y k) X.law :=
    (hl k).integrable_iff.mpr hi
  have hs := integrable_finsetSum _ hy
  have he (ω : Ω) : (X.rise u r w ω)^2 ≤ ∑ k ∈ Finset.range m, Y k ω := by
    obtain ⟨y,hy',heq⟩ := X.rise_winner u r hw ω
    obtain ⟨k,hk,z,hz,rfl⟩ := hc y hy'
    rw [heq]
    refine (pow_le_pow_left₀ (le_max_right _ _) (X.le_riseAt u r (x k) hz ω) 2).trans ?_
    exact Finset.single_le_sum (f := fun k => Y k ω) (fun _ _ => sq_nonneg _) hk
  have hw' : Integrable (fun ω => (X.rise u r w ω)^2) X.law := by
    refine hs.mono' (X.riseAt_law h u r w 0).sq.aemeasurable_snd.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he ω
  refine ⟨hw',(integral_mono hw' hs he).trans_eq ?_⟩
  rw [integral_finsetSum _ hy]
  refine (Finset.sum_congr rfl fun k _ => (hl k).integral_eq).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

lemma rise_sq_mono (h : LineInput.{v}) (hb : 0 ≤ b) (hw : b ≤ w)
    (hi : Integrable (fun ω => (X.rise u r w ω)^2) X.law) :
    Integrable (fun ω => (X.rise u r b ω)^2) X.law ∧
      (∫ ω, (X.rise u r b ω)^2 ∂X.law) ≤ ∫ ω, (X.rise u r w ω)^2 ∂X.law := by
  have he (ω : Ω) : (X.rise u r b ω)^2 ≤ (X.rise u r w ω)^2 :=
    pow_le_pow_left₀ (X.rise_nonneg u r hb ω) (X.rise_mono u r hb hw ω) 2
  have hb' : Integrable (fun ω => (X.rise u r b ω)^2) X.law := by
    refine hi.mono' (X.riseAt_law h u r b 0).sq.aemeasurable_snd.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he ω
  exact ⟨hb',integral_mono hb' hi he⟩

end TetrominoDeposition.Ages.Diagram
