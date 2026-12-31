/-
Le Chen. Transfer the moment bounds to the laws of X and X'. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleMomentsBounds

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

namespace Triple

/-- The constant and threshold for a given order work for every coordinate. -/
lemma moments_of_map {Ω : Type} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}
    {P : ℕ → Measure Three.Point} {b : ℕ → ℝ} {ε : ℝ} {x y z : Ω → ℝ}
    (hs : Doubling.Scale b) (hx : Growth μ (size b ε) x)
    (hy : Growth μ (size b ε) y) (hz : Growth μ (size b ε) z)
    (hp : ∀ᶠ n : ℕ in atTop,
      P n = (μ n).map (fun w => ![x w / b n, y w / b n, z w / b n])) :
    Three.Moments P ε := by
  intro q hq
  let f : Fin 3 → Ω → ℝ := ![x, y, z]
  have hf (i : Fin 3) : Growth μ (size b ε) (f i) := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  choose C hC hc using fun i => (hf i).2 q hq
  obtain ⟨A, hA⟩ := Finite.bddAbove_range C
  have hle (i) : C i ≤ A := hA (Set.mem_range_self i)
  obtain ⟨_, _, hb⟩ := hs
  refine ⟨A, (hC 0).trans_le (hle 0), ?_⟩
  filter_upwards [hb, hp, eventually_all.mpr hc] with n hb hp hn
  have hb' : 0 < b n := lt_of_lt_of_le zero_lt_one hb.1
  let F : Ω → Three.Point := fun w => ![x w / b n, y w / b n, z w / b n]
  have hF (w : Ω) (i : Fin 3) : F w i = f i w / b n := by
    fin_cases i <;> rfl
  have hm : Measurable F := by
    refine measurable_pi_iff.mpr fun i => ?_
    simp_rw [hF]
    exact (hf i).1.div_const _
  intro i
  change P n = (μ n).map F at hp
  rw [hp]
  have hi : Measurable (fun a : Three.Point => a i) := measurable_pi_apply i
  have hg : Measurable (fun a : Three.Point => |a i| ^ q) :=
    (continuous_abs.measurable.comp hi).pow_const q
  have heq (w : Ω) : |F w i| ^ q = |f i w| ^ q / b n ^ q := by
    rw [hF, abs_div, abs_of_pos hb', div_pow]
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mpr ?_, ?_⟩
  · simp only [Function.comp_def, heq]
    exact (hn i).1.div_const _
  · rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
    simp_rw [heq]
    rw [integral_div]
    refine (div_le_div_of_nonneg_right (hn i).2 (by positivity : 0 ≤ b n ^ q)).trans ?_
    rw [size, mul_pow, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero q hb'.ne'),
      mul_comm (q : ℝ) (ε / 2), Real.rpow_mul_natCast (by positivity)]
    exact mul_le_mul_of_nonneg_right (hle i) (by positivity)

end Triple

open Triple

/-- Conditional on moments of the individual physical observations and
the two pushforward laws. These are the moment inputs to DoubleMoments. -/
theorem tripleMoments : TripleMoments := by
  intro b ε he hs μ ν _ _ P Q _ _ hg hw hl hp
  obtain ⟨hbase, hwalk, hunit⟩ := scale_bounds he hs
  obtain ⟨h₀, hp₁, hm₁, h₂, hf⟩ := hg
  obtain ⟨hpos, hneg, hpos', hneg'⟩ := hw
  have hzero := h₀.growth hbase
  constructor
  · exact moments_of_map hs (((h₂.growth hbase).sub hzero).sub (hl.1.growth hunit))
      (((hpos.growth hwalk).add (hp₁.growth hbase)).sub hzero)
      (((hneg.growth hwalk).add (hm₁.growth hbase)).sub hzero)
      (hp.mono fun _ h => h.1)
  · exact moments_of_map hs ((hf.growth hbase).sub (hl.2.growth hunit))
      (hpos'.growth hwalk) (hneg'.growth hwalk) (hp.mono fun _ h => h.2)

end TetrominoDeposition.Endgame
