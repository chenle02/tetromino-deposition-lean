/-
Le Chen. L:mix-shells, one good field at all lengths from s₀ to S₁: the bounds of
L:mix-nesting, the ratios of the scale, connections at every length, and which paths are
nearly least on their pieces. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RadiusPaths
public import TetrominoDeposition.Mix.NestedChoice
public import TetrominoDeposition.Shells.Variables.Ordinary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Radii

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Variables Nested

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {Y : AxisZ} {o : ZeroOption} {p : History}
  {a b d e : Layer} {A : ℝ → ℝ}
  {qs lam ε M f γ W r s₀ S₁ N κ Z B₀ C t₁ α₀ R s t h : ℝ} {m k : ℕ}

/-- The field at the radius r and all lengths from s₀ to S₁. The exponent α₀ is the lower exponent
of the scale. -/
structure Field (X : Diagram S) (Y : AxisZ) (A : ℝ → ℝ)
    (qs lam ε M f γ W r s₀ S₁ N κ Z B₀ C t₁ α₀ R : ℝ) (m k : ℕ) : Prop where
  bound : ∀ s, s₀ ≤ s → s ≤ S₁ →
    NestedBound X (A s) qs lam ε M f γ W s r (shellAllowance κ Z r s) N k Y
  scale : ∀ s, s₀ ≤ s → IsScale X s (A s)
  ratio : ∀ s t, s₀ ≤ s → s ≤ t → (t / s) ^ α₀ / R ≤ A t / A s ∧ A t / A s ≤ Real.sqrt (t / s)
  width : ∀ s, s₀ ≤ s → B₀ * (A s ^ 2 / s) < qs
  shape : ShapeOk X lam qs B₀ C t₁ m
  cut : Cutting Y
  t₁_one : 1 ≤ t₁
  s₀_ge : t₁ ≤ s₀
  r_ge : s₀ ≤ r
  r_le : r ≤ S₁
  eps : 0 < ε
  eps_le : ε ≤ 1 / 4
  M_one : 1 ≤ M
  f_pos : 0 < f
  γ_pos : 0 < γ
  W_two : 2 ≤ W
  κ_pos : 0 < κ
  Z_one : 1 ≤ Z
  B₀_two : 2 ≤ B₀
  C_one : 1 ≤ C
  R_one : 1 ≤ R
  α₀_pos : 0 < α₀

/-- Φ vanishes for a return. -/
lemma shape_zero (hl : 0 ≤ lam) (hh : 0 ≤ h) : costShape X lam h 0 ≤ 0 := by
  obtain ⟨hv, -, hs, -⟩ := sticky_speed X
  refine csSup_le ((nonempty_Icc.2 (by linarith)).image _) ?_
  rintro _ ⟨p, -, rfl⟩
  have h1 := hv.2 (mem_univ p) (mem_univ (-p)) (show (0:ℝ) ≤ 1 / 2 by norm_num)
    (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h1
  rw [(hs p).1, show 1 / 2 * p + 1 / 2 * -p = 0 by ring] at h1
  have h2 : 0 ≤ Shells.Variables.kappa X.speed p := by
    unfold Shells.Variables.kappa; linarith
  have := mul_nonneg hh h2
  simp only [mul_zero, zero_sub]
  linarith

namespace Field

section
variable (g : Field X Y A qs lam ε M f γ W r s₀ S₁ N κ Z B₀ C t₁ α₀ R m k)
include g

lemma one_le (hs : s₀ ≤ s) : 1 ≤ s := (g.t₁_one.trans g.s₀_ge).trans hs

lemma r_one : 1 ≤ r := g.one_le g.r_ge

lemma A_one (hs : s₀ ≤ s) : 1 ≤ A s := (g.scale s hs).1

lemma budget (hs : s₀ ≤ s) : 1 ≤ shellAllowance κ Z r s :=
  budget_one g.κ_pos.le g.Z_one (by linarith [g.r_one]) (by linarith [g.one_le hs])

lemma budget_r : shellAllowance κ Z r r = Z := by
  have : r ≠ 0 := by linarith [g.r_one]
  unfold shellAllowance
  rw [div_self this, max_self, Real.one_rpow, mul_one]

/-- The bounds at the radius itself. -/
lemma near : Near X Y (A r) qs lam ε M f γ W r Z N B₀ C t₁ m k where
  bound := by simpa only [g.budget_r] using g.bound r g.r_ge g.r_le
  shape := g.shape
  cut := g.cut
  eps := g.eps
  eps_le := g.eps_le
  M := g.M_one
  f := g.f_pos
  γ := g.γ_pos
  W := by linarith [g.W_two]
  v := g.Z_one
  A := g.A_one g.r_ge
  r := g.r_one
  C := g.C_one

/-- The scale at a longer length. -/
lemma grow (hs : s₀ ≤ s) (hst : s ≤ t) {J : ℝ} (hJ : 1 ≤ J) (ht : t ≤ J * s) :
    A t ≤ J * A s ∧ A t ^ 2 ≤ J * A s ^ 2 := by
  have h1 := (g.ratio s t hs hst).2
  have hs0 : 0 < s := by linarith [g.one_le hs]
  have hA := g.A_one hs
  have hB := g.A_one (hs.trans hst)
  have h2 : t / s ≤ J := (div_le_iff₀ hs0).2 ht
  have h3 : 0 ≤ t / s := div_nonneg (by linarith) hs0.le
  constructor
  · rw [← div_le_iff₀ (by linarith)]
    exact h1.trans (Real.sqrt_le_iff.2 ⟨by linarith, h2.trans (by nlinarith)⟩)
  · rw [← div_le_iff₀ (by positivity), ← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 2).trans
      ((Real.sq_sqrt h3).trans_le h2)

/-- The scale at a short length. -/
lemma shrink {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hs : s₀ ≤ τ * r) :
    A (τ * r) ≤ R * τ ^ α₀ * A r := by
  have hr := g.r_one
  have h1 := (g.ratio (τ * r) r hs (mul_le_of_le_one_left (by linarith) hτ1)).1
  have hA := g.A_one hs
  have hR := g.R_one
  rw [show r / (τ * r) = τ⁻¹ by field_simp, Real.inv_rpow hτ.le, div_le_div_iff₀ (by linarith)
    (by linarith)] at h1
  have h2 : 0 < τ ^ α₀ := by positivity
  calc A (τ * r) = τ ^ α₀ * ((τ ^ α₀)⁻¹ * A (τ * r)) := by field_simp
    _ ≤ τ ^ α₀ * (A r * R) := mul_le_mul_of_nonneg_left h1 h2.le
    _ = _ := by ring

/-- **A connection at the length s.** The displacement is at most G A_s², and l bounds the two ends
in the same units. -/
lemma connect (hs : s₀ ≤ s) (hs' : s ≤ S₁) (ha : IsLayer o a) (hb : IsLayer o b)
    (hw : InWindow X W s r a b) (hlo : s ≤ W * ageBetween X a b) {x y : ℤ} {G l : ℝ}
    (hG : 0 ≤ G) (hx : |(x:ℝ)| ≤ N) (hy : |(y:ℝ)| ≤ N) (hz : |(y:ℝ) - x| ≤ G * A s ^ 2)
    (hslow : B₀ * (G * W * (A s ^ 2 / s)) < qs)
    (hl : max |(x:ℝ)| |(y:ℝ)| ≤ l * A s ^ 2) (hage : s₀ ≤ ageBetween X a b) :
    ∃ q, Endpoints Y o a b x y q ∧ historyCost X q ≤
      (2 * C * W * (1 + G * W) ^ m + M * (shellAllowance κ Z r s + Real.log (3 + l)) ^ k) *
        A s := by
  have hW := g.W_two
  have hM := g.M_one
  have hC := g.C_one
  have hs0 : 0 < s := by linarith [g.one_le hs]
  have hA : 0 < A s := by linarith [g.A_one hs]
  have hV := g.budget hs
  let u := ageBetween X a b
  have hu : 0 < u := by linarith [g.one_le hage]
  have hAu : 0 < A u := by linarith [g.A_one hage]
  -- the two scales are comparable
  have hup : A u ≤ W * A s ∧ A s ^ 2 ≤ W * A u ^ 2 := by
    rcases le_total s u with h | h
    · exact ⟨(g.grow hs h (by linarith) hw.2.2).1, (pow_le_pow_left₀ hA.le
        (scale_le hs0.le h (g.scale s hs) (g.scale u hage)) 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) (by linarith))⟩
    · exact ⟨(scale_le hu.le h (g.scale u hage) (g.scale s hs)).trans
        (le_mul_of_one_le_left hA.le (by linarith)), (g.grow hage h (by linarith) hlo).2⟩
  have hzu : |(y:ℝ) - x| / A u ^ 2 ≤ G * W := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ G * A s ^ 2 := hz
      _ ≤ G * (W * A u ^ 2) := mul_le_mul_of_nonneg_left hup.2 hG
      _ = _ := by ring
  have hsp : B₀ * (|(y:ℝ) - x| / u) < qs := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by linarith [g.B₀_two])) hslow
    rw [div_le_iff₀ hu]
    calc _ ≤ G * A s ^ 2 := hz
      _ = G * (A s ^ 2 / s) * s := by field_simp
      _ ≤ G * (A s ^ 2 / s) * (W * u) := mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = _ := by ring
  have hhalf : |(y:ℝ) - x| ≤ qs * u / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hu] at hsp
    have := mul_le_mul_of_nonneg_right g.B₀_two (abs_nonneg ((y:ℝ) - x))
    linarith
  obtain ⟨q, hq, hq'⟩ := (g.bound s hs hs').upper o a b ha hb hw
    ((div_le_iff₀ (by linarith)).2 (hlo.trans_eq (mul_comm _ _))) x y hx hy hhalf
  refine ⟨q, hq, hq'.trans ?_⟩
  have h1 := g.shape.high u (A u) _ (g.s₀_ge.trans hage) (g.scale u hage) (g.width u hage) hsp
  have hΦ := g.shape.nonneg u ((y:ℝ) - x) hu.le
  have h2 : (1 + ε) * costShape X lam u ((y:ℝ) - x) ≤ 2 * C * W * (1 + G * W) ^ m * A s := by
    calc _ ≤ 2 * (C * A u * (1 + |(y:ℝ) - x| / A u ^ 2) ^ m) :=
          mul_le_mul (by linarith [g.eps_le]) h1 hΦ two_pos.le
      _ ≤ 2 * (C * (W * A s) * (1 + G * W) ^ m) := by gcongr; exact hup.1
      _ = _ := by ring
  have h3 : max |(x:ℝ)| |(y:ℝ)| / A s ^ 2 ≤ l := (div_le_iff₀ (by positivity)).2 hl
  have h30 : 0 ≤ max |(x:ℝ)| |(y:ℝ)| / A s ^ 2 := by positivity
  have h4 : Real.log (2 + (1 + max |(x:ℝ)| |(y:ℝ)| / A s ^ 2)) ≤ Real.log (3 + l) :=
    Real.log_le_log (by linarith) (by linarith)
  have h5 : 0 ≤ Real.log (2 + (1 + max |(x:ℝ)| |(y:ℝ)| / A s ^ 2)) :=
    Real.log_nonneg (by linarith)
  have h6 : M * A s * (shellAllowance κ Z r s +
      Real.log (2 + (1 + max |(x:ℝ)| |(y:ℝ)| / A s ^ 2))) ^ k ≤
        M * A s * (shellAllowance κ Z r s + Real.log (3 + l)) ^ k := by gcongr
  exact (add_le_add h2 h6).trans_eq (by ring)

end

end Field

/-! ### Paths that are nearly least on their pieces -/

/-- A least path is least on every piece, with the same option. -/
lemma least_piece (hc : Cutting Y) (hp : p.Valid Y o) {w : ℝ} (h : Optimal Y o w p)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) {q : History}
    (hq : Endpoints Y o a b (p.site a) (p.site b) q) :
    (p.restrict a b).cost w ≤ q.cost w := by
  have hl := cut_endpoints hc hp (on_first hp) ha ha.2.1
  rw [at_first hp] at hl
  have hr := cut_endpoints hc hp hb (on_last hp) hb.2.2
  obtain ⟨z, hz, he⟩ := paste hc hl hq hr w
  have hh := h z hz
  rw [he, cost_three hc hp ha hb hab] at hh
  linarith

/-- An offered path is nearly least on every piece that contains the option at zero. -/
lemma offered_piece (hc : Cutting Y) {w σ : ℝ} (h : Variables.Offered Y o w σ p)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) (hl : p.first = a ∨ a ≤ before 0)
    (hr : b = p.last ∨ after 0 ≤ b) {q : History}
    (hq : Endpoints Y none (Variables.ordinary a) (Variables.ordinary b) (p.site a) (p.site b) q) :
    (p.restrict a b).cost w ≤ q.cost w + σ := by
  have hp := h.1
  obtain ⟨l, he, hl'⟩ := preserve_exterior hc hp (on_first hp) ha ha.2.1 (hl.imp_right Or.inl) w
  obtain ⟨r, hf, hr'⟩ := preserve_exterior hc hp hb (on_last hp) hb.2.2 (hr.imp_right Or.inr) w
  obtain ⟨z, hz, hz'⟩ := paste hc he hq hf w
  have g := h.2 z hz.1 (hz.2.1.trans (at_first hp))
  rw [hz', hl', hr', cost_three hc hp ha hb hab] at g
  linarith

end TetrominoDeposition.Mix.Radii
