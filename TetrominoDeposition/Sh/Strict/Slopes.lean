/-
Le Chen. T:sh-order, Q3 (E3 of P:sh-equilibrium). The rungs of the ladder. When the derivative
of a strictly convex function is Hölder, there are slopes u_0 > u_1 > ... with a margin at
least c q^j between u_{j+1} and u_j. The margin replaces the product l_j (s_j^+ - s_j^-) of
the book. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Strict.SlopeOrder
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Strict

variable {g g' : ℝ → ℝ} {lo hi C β : ℝ}

/-- g is convex on [lo,hi] and its derivative g' there is Hölder of order β. -/
structure Bent (g g' : ℝ → ℝ) (lo hi C β : ℝ) : Prop where
  convex : StrictConvexOn ℝ (Icc lo hi) g
  deriv : ∀ x ∈ Icc lo hi, HasDerivAt g (g' x) x
  holder : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, |g' x - g' y| ≤ C * |x - y| ^ β

namespace Bent

lemma tangent (h : Bent g g' lo hi C β) {x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
    g x + g' x * (y - x) ≤ g y := by
  rcases lt_trichotomy x y with l | rfl | l
  · have k := h.convex.convexOn.le_slope_of_hasDerivAt hx hy l (h.deriv x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 l)] at k
    linarith
  · simp
  · have k := h.convex.convexOn.slope_le_of_hasDerivAt hy hx l (h.deriv x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 l)] at k
    linarith

lemma strict (h : Bent g g' lo hi C β) {x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi)
    (l : x < y) : g' x < g' y :=
  (h.convex.lt_slope_of_hasDerivAt hx hy l (h.deriv x hx)).trans
    (h.convex.slope_lt_of_hasDerivAt hx hy l (h.deriv y hy))

lemma lt_of_deriv (h : Bent g g' lo hi C β) {x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi)
    (l : g' x < g' y) : x < y := by
  by_contra hc
  rcases (not_lt.1 hc).eq_or_lt with e | e
  · rw [e] at l; exact lt_irrefl _ l
  · exact lt_asymm l (h.strict hy hx e)

lemma continuousOn (h : Bent g g' lo hi C β) (hβ : 0 < β) : ContinuousOn g' (Icc lo hi) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have k : Tendsto (fun y : ℝ => C * |y - x| ^ β) (𝓝[Icc lo hi] x) (𝓝 0) := by
    have c : Continuous fun y : ℝ => C * |y - x| ^ β :=
      continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const fun _ => .inr hβ.le)
    have := c.tendsto x
    simp only [sub_self, abs_zero, Real.zero_rpow hβ.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ k
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq]
  exact h.holder y hy x hx

/-- The supporting line at b lies below g at u by a power of the change of the derivative. -/
lemma gap (h : Bent g g' lo hi C β) (hC : 0 < C) (hβ : 0 < β) {b u D : ℝ} (hb : b ∈ Icc lo hi)
    (hu : u ∈ Icc lo hi) (hD : 0 < D) (e : |g' u - g' b| = D) :
    g b + g' b * (u - b) + D / 2 * (D / (2 * C)) ^ β⁻¹ ≤ g u := by
  set l := (D / (2 * C)) ^ β⁻¹ with hl
  have l0 : 0 < l := Real.rpow_pos_of_pos (by positivity) _
  have lβ : C * l ^ β = D / 2 := by
    rw [hl, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ.ne', Real.rpow_one]
    field_simp
  have far : l < |u - b| := by
    by_contra hc
    have k := h.holder u hu b hb
    have := Real.rpow_le_rpow (abs_nonneg _) (not_lt.1 hc) hβ.le
    have := mul_le_mul_of_nonneg_left this hC.le
    linarith
  rcases lt_trichotomy b u with o | rfl | o
  · rw [abs_of_pos (sub_pos.2 o)] at far
    rw [abs_of_pos (sub_pos.2 (h.strict hb hu o))] at e
    have hy : u - l ∈ Icc lo hi := ⟨by linarith [hb.1], by linarith [hu.2]⟩
    have k := h.holder u hu (u - l) hy
    rw [sub_sub_cancel, abs_of_pos l0, lβ] at k
    have k1 := h.tangent hy hu
    have k2 := h.tangent hb hy
    have k3 : D / 2 ≤ g' (u - l) - g' b := by linarith [(abs_le.1 k).2]
    have := mul_le_mul_of_nonneg_right k3 l0.le
    linarith
  · simp only [sub_self, abs_zero] at e; linarith
  · rw [abs_of_neg (sub_neg.2 o)] at far
    rw [abs_of_neg (sub_neg.2 (h.strict hu hb o))] at e
    have hy : u + l ∈ Icc lo hi := ⟨by linarith [hu.1], by linarith [hb.2]⟩
    have k := h.holder u hu (u + l) hy
    rw [show u - (u + l) = -l by ring, abs_neg, abs_of_pos l0, lβ] at k
    have k1 := h.tangent hy hu
    have k2 := h.tangent hb hy
    have k3 : D / 2 ≤ g' b - g' (u + l) := by linarith [(abs_le.1 k).1]
    have := mul_le_mul_of_nonneg_right k3 l0.le
    linarith

end Bent

/-- Slopes u_0, u_1, ... in [lo,hi] with margins c q^j. -/
def Rungs (g : ℝ → ℝ) (lo hi c q : ℝ) (u b σ : ℕ → ℝ) : Prop :=
  0 < c ∧ c ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧ ∀ j, u j ∈ Icc lo hi ∧ b j ∈ Icc lo hi ∧
    Margin g (u (j+1)) (b j) (u j) (σ j) (c * q^j)

theorem rungs_exist (h : Bent g g' lo hi C β) (hC : 0 < C) (hβ : 0 < β) (hlt : lo < hi) :
    ∃ c q u b σ, Rungs g lo hi c q u b σ := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hlt.le⟩
  have hhi : hi ∈ Icc lo hi := ⟨hlt.le, le_rfl⟩
  set m := g' hi - g' lo with hm
  have m0 : 0 < m := sub_pos.2 (h.strict hlo hhi hlt)
  have iv : ∀ s ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc lo hi, g' v = g' lo + s * m := by
    intro s hs
    refine intermediate_value_Icc hlt.le (h.continuousOn hβ) ⟨?_, ?_⟩
    · have := mul_nonneg hs.1 m0.le; linarith
    · have := mul_le_mul_of_nonneg_right hs.2 m0.le; linarith
  choose! v hv ev using iv
  let r : ℕ → ℝ := fun j => (1/2:ℝ)^j
  have r0 (j : ℕ) : 0 < r j := by positivity
  have r1 (j : ℕ) : r j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have rs (j : ℕ) : r (j+1) = r j / 2 := by simp only [r, pow_succ]; ring
  have mu (j : ℕ) : r j ∈ Icc (0:ℝ) 1 := ⟨(r0 j).le, r1 j⟩
  have mb (j : ℕ) : 3/4 * r j ∈ Icc (0:ℝ) 1 := ⟨by have := r0 j; positivity, by linarith [r1 j]⟩
  let c₀ := m / 8 * (m / (8 * C)) ^ β⁻¹
  have c0 : 0 < c₀ := by positivity
  refine ⟨min c₀ 1, (1/2) * (1/2:ℝ) ^ β⁻¹, fun j => v (r j), fun j => v (3/4 * r j),
    fun j => g' (v (3/4 * r j)), lt_min c0 one_pos, min_le_right _ _, by positivity, ?_, ?_⟩
  · have : (1/2:ℝ) ^ β⁻¹ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    linarith
  · intro j
    have eu := ev _ (mu j)
    have eu' := ev _ (mu (j+1))
    have eb := ev _ (mb j)
    rw [rs] at eu'
    have rm : 0 < r j * m := mul_pos (r0 j) m0
    have val : min c₀ 1 * ((1/2) * (1/2:ℝ) ^ β⁻¹) ^ j ≤
        r j * m / 4 / 2 * (r j * m / 4 / (2 * C)) ^ β⁻¹ := by
      have e1 : r j * m / 4 / (2 * C) = r j * (m / (8 * C)) := by field_simp; ring
      have e2 : ((1/2:ℝ) ^ β⁻¹) ^ j = r j ^ β⁻¹ := by
        simp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
      rw [e1, Real.mul_rpow (r0 j).le (by positivity), mul_pow, e2]
      have k := mul_le_mul_of_nonneg_right (min_le_left c₀ 1)
        (show 0 ≤ r j * r j ^ β⁻¹ from mul_nonneg (r0 j).le (Real.rpow_nonneg (r0 j).le _))
      calc _ ≤ c₀ * (r j * r j ^ β⁻¹) := k
        _ = _ := by simp only [c₀]; ring
    refine ⟨hv _ (mu j), hv _ (mb j), h.lt_of_deriv (hv _ (mu (j+1))) (hv _ (mb j)) ?_,
      h.lt_of_deriv (hv _ (mb j)) (hv _ (mu j)) ?_, ?_, ?_⟩
    · change g' (v (r (j+1))) < g' (v (3/4 * r j))
      rw [rs, eu', eb]; linarith
    · change g' (v (3/4 * r j)) < g' (v (r j))
      rw [eu, eb]; linarith
    · have k := h.gap hC hβ (hv _ (mb j)) (hv _ (mu (j+1))) (D := r j * m / 4) (by positivity) (by
        rw [rs, eu', eb, abs_of_neg (by linarith)]; ring)
      change _ ≤ g (v (r (j+1)))
      linarith
    · have k := h.gap hC hβ (hv _ (mb j)) (hv _ (mu j)) (D := r j * m / 4) (by positivity) (by
        rw [eu, eb, abs_of_pos (by linarith)]; ring)
      linarith

end TetrominoDeposition.Sh.Strict
