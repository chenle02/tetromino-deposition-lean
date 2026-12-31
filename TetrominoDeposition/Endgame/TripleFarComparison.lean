/-
Le Chen. The four whole-path costs and the comparison on the extended law. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFarCancellation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Far

variable {Λ : ℕ → Measure FarSample} {u : ℕ → ℝ}

/-- Pull back each moment with the actual map of observations. -/
lemma pull {Ω : Type} [MeasurableSpace Ω] {μ : ℕ → Measure Ω} {f : Ω → ℝ}
    {p : FarSample → Ω} (hp : Measurable p)
    (h : ∀ᶠ n : ℕ in atTop, (Λ n).map p = μ n) (hf : Growth μ u f) :
    Growth Λ u (fun s => f (p s)) := by
  refine ⟨hf.1.comp hp, ?_⟩
  intro q hq
  obtain ⟨C, hC, hc⟩ := hf.2 q hq
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, hc] with n hn hh
  rw [← hn] at hh
  have hi := hh.1
  rw [integral_map hp.aemeasurable hi.aestronglyMeasurable] at hh
  exact ⟨(integrable_map_measure hi.aestronglyMeasurable hp.aemeasurable).mp hi, hh.2⟩

/-- The error in each restricted difference is the difference of its two losses. -/
lemma cut_costs {r : ℕ → ℕ} {M : ℕ → Measure MiddleSample}
    (h : Cuts r M Λ) {L : ℝ} (hL : 0 < L) (hu : Below (fun n => (n : ℝ) ^ (-L)) u) :
    Growth Λ u (fun s => gain s - cutG s) ∧ Growth Λ u (fun s => jump s - cutJ s) := by
  have hi (i : CutGain) : Growth Λ u (fun s => s.2.2 i) :=
    pull measurable_snd.snd (Eventually.of_forall fun _ => rfl) ((h.2 L hL i).growth hu)
  constructor
  · convert (hi .two).sub (hi .zero) using 1
    funext s
    unfold gain cutG
    ring
  · convert (hi .plus).sub (hi .minus) using 1
    funext s
    unfold jump cutJ
    ring

variable [∀ n, IsProbabilityMeasure (Λ n)] {b : ℕ → ℝ} {ε : ℝ}

lemma change_gain {x : FarSample → ℝ}
    (he : 0 < ε) (hs : Doubling.Scale b) (hn : ∀ᶠ n : ℕ in atTop, b n ≤ (n : ℝ))
    (hg : Growth Λ (size b ε) gain) (hx : Growth Λ (size b ε) x)
    (hl : ∀ L : ℝ, 0 < L → Growth Λ (fun n => (n : ℝ) ^ (-L)) (fun s => gain s - cutG s)) :
    Doubling.Negligible (fun n => covariance gain (fun s => x s ^ 2) (Λ n) -
      covariance cutG (fun s => x s ^ 2) (Λ n)) := by
  simpa only [sub_sub_cancel] using loss_error he hs hn hg hx hl

/-- Compare the original covariances in three steps. Both changes of
the center gain are in the same direction, so the last error is subtracted. -/
lemma comparison {r : ℕ → ℕ} {M : ℕ → Measure MiddleSample}
    (he : 0 < ε) (hs : Doubling.Scale b) (hn : ∀ᶠ n : ℕ in atTop, b n ≤ (n : ℝ))
    (hg : Growth Λ (size b ε) gain) (hj : Growth Λ (size b ε) jump)
    (hd : Growth Λ (size b ε) delta) (hc : Cuts r M Λ) (hsep : Separated Λ)
    (hi : ∀ᶠ n : ℕ in atTop, MemLp (fun s => s.2.1 ^ 2) 2 (Λ n)) :
    Doubling.Negligible (fun n =>
      covariance gain (fun s => (delta s + jump s) ^ 2) (Λ n) -
        covariance gain (fun s => delta s ^ 2) (Λ n)) := by
  have hl (L : ℝ) (hL : 0 < L) := cut_costs hc hL
    (u := fun n => (n : ℝ) ^ (-L)) (Eventually.of_forall fun n => by
      have hp := Real.rpow_nonneg (Nat.cast_nonneg n) (-L)
      exact ⟨hp, by dsimp; linarith⟩)
  have hu : Below (fun n => (n : ℝ) ^ (-(1 : ℝ))) (size b ε) := by
    filter_upwards [(scale_bounds he hs).2.2, eventually_ge_atTop 1] with n h hn
    have ht : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
      (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)).trans h.2⟩
  obtain ⟨h₀, h₁⟩ := cut_costs hc zero_lt_one hu
  have hg' : Growth Λ (size b ε) cutG := by
    simpa only [sub_sub_cancel] using hg.sub h₀
  have hj' : Growth Λ (size b ε) cutJ := by
    simpa only [sub_sub_cancel] using hj.sub h₁
  have hx := hd.add hj
  have hy := hd.add hj'
  have hdiff : ∀ L : ℝ, 0 < L → Growth Λ (fun n => (n : ℝ) ^ (-L))
      (fun s => (delta s + jump s) - (delta s + cutJ s)) := by
    intro L hL
    simpa only [add_sub_add_left_eq_sub] using (hl L hL).2
  have hA := change_gain he hs hn hg hx (fun L hL => (hl L hL).1)
  have hB := square_error he hs hn hg' hx hy hdiff
  have hC := change_gain he hs hn hg hd (fun L hL => (hl L hL).1)
  intro m hm
  obtain ⟨A, ha, h₁⟩ := hA m hm
  obtain ⟨B, hb, h₂⟩ := hB m hm
  obtain ⟨C, hc, h₃⟩ := hC m hm
  refine ⟨A + B + C, by positivity, ?_⟩
  filter_upwards [h₁, h₂, h₃, hi, hsep, second hg', fourth hj', fourth hd, fourth hy]
    with n h₁ h₂ h₃ hi hsep hg hj hd hy
  rw [cancel hg hj hi hd hy hsep.1 hsep.2.1 hsep.2.2] at h₂
  rw [abs_sub_comm] at h₃
  rw [add_mul, add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)) h₃)

end TetrominoDeposition.Endgame.Triple.Far
