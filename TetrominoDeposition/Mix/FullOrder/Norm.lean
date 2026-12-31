/-
Le Chen. Clause 7 of T:mix-order at the Brownian endpoint α = 0: the L^q norms of the score
about its mean and about s g(0) pass from the positive fractions to zero with the same
constants. About a fixed centre the q-th moments converge, and the triangle inequality in L^q
moves the centre. Book, Chapter 1. Unit B of milestone 4.
-/
module

public import TetrominoDeposition.Mix.FullOrderTarget
import TetrominoDeposition.Mix.FractionZero

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

universe u

namespace FullOrderNorm

variable {S : Type*} [MeasurableSpace S] {P : Measure S}

/-- The L^q norm of X about b. -/
def about (P : Measure S) (q : ℝ) (X : S → ℝ) (b : ℝ) : ℝ :=
  (eLpNorm (fun ω => X ω - b) (ENNReal.ofReal q) P).toReal

/-- The q-th power of the distance to b has polynomial growth. -/
lemma growth {q : ℝ} (hq : 1 ≤ q) (b : ℝ) :
    ∃ (C : ℝ) (p : ℕ), ∀ x : ℝ, |(|x - b| ^ q)| ≤ C * (1 + |x|) ^ p := by
  refine ⟨(1 + |b|) ^ ⌈q⌉₊, ⌈q⌉₊, fun x => ?_⟩
  have h1 : |x - b| ≤ (1 + |b|) * (1 + |x|) := by
    nlinarith [abs_sub x b, abs_nonneg x, abs_nonneg b]
  have h2 : 1 ≤ (1 + |b|) * (1 + |x|) := by nlinarith [abs_nonneg x, abs_nonneg b]
  rw [abs_of_nonneg (by positivity), ← mul_pow, ← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_le h2 (Nat.le_ceil q))

/-- An integrable q-th power gives the L^q class and the norm. -/
lemma power {q : ℝ} (hq : 1 ≤ q) {X : S → ℝ} (mX : Measurable X) {b : ℝ}
    (hi : Integrable (fun ω => |X ω - b| ^ q) P) :
    MemLp (fun ω => X ω - b) (ENNReal.ofReal q) P ∧
      about P q X b = (∫ ω, |X ω - b| ^ q ∂P) ^ q⁻¹ := by
  have h0 : ENNReal.ofReal q ≠ 0 := by simpa using (by linarith : 0 < q)
  have hr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal (by linarith)
  have hm : MemLp (fun ω => X ω - b) (ENNReal.ofReal q) P := by
    rw [← integrable_norm_rpow_iff (mX.sub_const b).aestronglyMeasurable h0 ENNReal.ofReal_ne_top]
    simpa only [hr, Real.norm_eq_abs] using hi
  refine ⟨hm, ?_⟩
  rw [about, hm.eLpNorm_eq_integral_rpow_norm h0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal]
  · simp only [hr, Real.norm_eq_abs]
  · positivity

/-- The centre moves the norm by at most its own motion. -/
lemma move [IsProbabilityMeasure P] {q : ℝ} (hq : 1 ≤ q) {X : S → ℝ} {b : ℝ} (d : ℝ)
    (h : MemLp (fun ω => X ω - b) (ENNReal.ofReal q) P) :
    about P q X d ≤ about P q X b + |b - d| := by
  have h1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have e : (fun ω => X ω - d) = (fun ω => X ω - b) + fun _ => b - d := by
    funext ω
    simp
  have t := eLpNorm_add_le (f := fun ω => X ω - b) (g := fun _ => b - d) (μ := P) h1
  rw [← e, eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero P), measure_univ,
    ENNReal.one_rpow, mul_one] at t
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h.eLpNorm_ne_top, by simp⟩) t
  rwa [ENNReal.toReal_add h.eLpNorm_ne_top (by simp), toReal_eNorm, Real.norm_eq_abs] at this

/-- The norm about any centre is finite once it is finite about one. -/
lemma class_move [IsProbabilityMeasure P] {q : ℝ} {X : S → ℝ} {b : ℝ} (d : ℝ)
    (h : MemLp (fun ω => X ω - b) (ENNReal.ofReal q) P) :
    MemLp (fun ω => X ω - d) (ENNReal.ofReal q) P := by
  convert h.add (memLp_const (b - d)) using 1
  funext ω
  simp

end FullOrderNorm

open FullOrderNorm FractionZero

/-- **Clause 7 at fraction zero**, at every order q ≥ 1 and for all constants. -/
theorem scoreNormZero (q lo hi s₀ : ℝ) (hq : 1 ≤ q) : ScoreNormZero.{u} q lo hi s₀ := by
  intro L hp
  obtain ⟨k, hk, -⟩ := L.2
  refine ⟨k 0, hk 0, fun S' _ Q _ G' h' s hs x hx => ?_⟩
  obtain ⟨α, S, _, P, _, G, hpos, hα, h⟩ := scores_near.{u}
  choose g hg norms using fun n => hp (α n) (hpos n)
  -- the centres at the positive fractions
  obtain ⟨y, hy, ly⟩ : ∃ y : ℕ → ℝ, (∀ n, y n = ∫ ω, G n ω s ∂P n ∨ y n = s * g n 0) ∧
      Tendsto y atTop (𝓝 x) := by
    rcases hx with rfl | rfl
    · exact ⟨_, fun n => .inl rfl, (score_limit L hα h h' s (F := fun x => x) continuous_id
        ⟨1, 1, fun x => by linarith⟩).2.2⟩
    · exact ⟨_, fun n => .inr rfl, (speed_limit L hα hg (hk 0) 0).const_mul _⟩
  have lim := score_limit L hα h h' s (F := fun z => |z - x| ^ q)
    ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ => .inr (by linarith)) (growth hq x)
  obtain ⟨cl, e⟩ := power hq (score_measurable h' s) lim.2.1
  have at_n (n : ℕ) := power hq (score_measurable (h n) s) (lim.1 n)
  have fixed : Tendsto (fun n => about (P n) q (fun ω => G n ω s) x) atTop
      (𝓝 (about Q q (fun ω => G' ω s) x)) := by
    simp only [e, fun n => (at_n n).2]
    exact lim.2.2.rpow_const (.inr (by positivity))
  have gap : Tendsto (fun n => |x - y n|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := x)).sub ly |>.abs
  have moving : Tendsto (fun n => about (P n) q (fun ω => G n ω s) (y n)) atTop
      (𝓝 (about Q q (fun ω => G' ω s) x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using fixed.sub gap)
      (by simpa using fixed.add gap) (fun n => ?_) fun n => move hq _ (at_n n).1
    have := move hq x (class_move (y n) (at_n n).1)
    rw [abs_sub_comm] at this
    exact sub_le_iff_le_add.2 this
  have bounds (n : ℕ) := (norms n (S n) (P n) (G n) (h n) s hs (y n) (hy n)).2
  exact ⟨cl, ge_of_tendsto' moving fun n => (bounds n).1,
    le_of_tendsto' moving fun n => (bounds n).2⟩

end TetrominoDeposition.Mix
