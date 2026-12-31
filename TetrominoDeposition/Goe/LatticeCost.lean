/-
Le Chen. T:goe-flat, one realization: the dual is at least of the order min(x²/h, |x|),
and the cost comparison gives both lines of E:goe-lattice-1. No probability. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.LatticeTarget
public import TetrominoDeposition.Goe.CompactScale
import TetrominoDeposition.Goe.CompactPath
import TetrominoDeposition.Shells.Intervals.Extend
import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Shells.Variables

/-- The dual with linear continuation is at least of the order min(x²/h, |x|), for every x. -/
lemma dual_floor {F : Shape} {S : Scales} {v : ℝ → ℝ} {B₀ : ℝ} (hF : F.Valid S v B₀)
    (hk : ∃ c C p₀ : ℝ, 0 < c ∧ 0 < p₀ ∧ ∀ p : ℝ, |p| ≤ p₀ →
      c * p ^ 2 ≤ v p - v 0 ∧ v p - v 0 ≤ C * p ^ 2) :
    ∃ b : ℝ, 0 < b ∧ ∀ h x : ℝ, 0 < h → b * min (|x| ^ 2 / h) |x| ≤ F.Φ h x := by
  obtain ⟨_, C, p₀, -, hp₀, k⟩ := hk
  set K := max C 1
  have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
  set q := min F.slope p₀
  have hq : 0 < q := lt_min hF.slope_pos hp₀
  refine ⟨min (q / 2) (1 / (4 * K)), by positivity, fun h x hh => ?_⟩
  set p := min q (|x| / (2 * K * h)) with hp
  have p0 : 0 ≤ p := le_min hq.le (by positivity)
  have key (σ : ℝ) (hσ : |σ| = 1) (hσx : σ * x = |x|) : p * |x| / 2 ≤ F.Φ h x := by
    have a1 : |σ * p| = p := by rw [abs_mul, hσ, one_mul, abs_of_nonneg p0]
    have a2 : σ * p ∈ Icc (-F.slope) F.slope :=
      abs_le.1 (a1.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have a3 := (hF.dual h x hh.le).1 (mem_image_of_mem _ a2)
    have a4 := (k (σ * p) (a1.le.trans ((min_le_left _ _).trans (min_le_right _ _)))).2
    have a5 : (σ * p) ^ 2 = p ^ 2 := by rw [← sq_abs, a1]
    rw [a5] at a4
    have a6 : v (σ * p) - v 0 ≤ K * p ^ 2 :=
      a4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg p))
    have a7 : 2 * K * h * p ≤ |x| := by
      have := (le_div_iff₀ (show 0 < 2 * K * h by positivity)).1 (min_le_right q _ : p ≤ _)
      linarith
    have a8 := mul_le_mul_of_nonneg_left a7 p0
    have a9 := mul_le_mul_of_nonneg_left a6 hh.le
    have a10 : σ * p * x = p * |x| := by rw [← hσx]; ring
    simp only [kappa, a10] at a3
    linarith
  have main : p * |x| / 2 ≤ F.Φ h x := by
    rcases le_total 0 x with hx | hx
    · exact key 1 (by simp) (by rw [one_mul, abs_of_nonneg hx])
    · exact key (-1) (by simp) (by rw [abs_of_nonpos hx]; ring)
  refine le_trans ?_ main
  have x0 := abs_nonneg x
  have m0 : 0 ≤ min (|x| ^ 2 / h) |x| := le_min (by positivity) x0
  rcases min_choice q (|x| / (2 * K * h)) with e | e
  · rw [hp, e]
    calc _ ≤ q / 2 * |x| :=
          mul_le_mul (min_le_left _ _) (min_le_right _ _) m0 (by positivity)
      _ = _ := by ring
  · rw [hp, e]
    calc _ ≤ 1 / (4 * K) * (|x| ^ 2 / h) :=
          mul_le_mul (min_le_right _ _) (min_le_left _ _) m0 (by positivity)
      _ = _ := by field_simp; ring

/-- A nonempty set of rewards has a maximum when the search is finite. -/
lemma greatest_cut {X : AxisZ} (hf : FiniteSearch X) {s t : ℝ} {i j : ℤ}
    (h : (cutRewards X s t i j).Nonempty) :
    IsGreatest (cutRewards X s t i j) (cutReward X s t i j) := by
  have sub : {p | Endpoints X none (before (-t)) (before (-s)) j i p} ⊆
      {p | p.Across X none (before (-t)) (before (-s)) ∧ p.start = j} :=
    fun p hp => ⟨hp.1, hp.2.1⟩
  have fin : (cutRewards X s t i j).Finite := ((hf none _ _ j).subset sub).image _
  exact fin.isCompact.isGreatest_sSup h

/-- The part of the logarithmic budget that does not depend on u. -/
def slabLog (η T M b₁ : ℝ) : ℝ :=
  Real.log (2 + T / η) + Real.log (2 + (M + 1) / (b₁ ^ 2 * root T ^ 2))

lemma slabLog_nonneg {η T M b₁ : ℝ} (hη : 0 < η) (hT : 0 < T) (hM : 0 ≤ M) :
    0 ≤ slabLog η T M b₁ := by
  have h1 : 0 ≤ T / η := by positivity
  have h2 : 0 ≤ (M + 1) / (b₁ ^ 2 * root T ^ 2) := by positivity
  exact add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))

/-- What is used on one realization, at one n. -/
structure Slab (X : AxisZ) (S : Scales) (F : Shape) (c n a T η M z u C b₁ b₂ b : ℝ) (k : ℕ) :
    Prop where
  axis : RegularAxis X
  search : FiniteSearch X
  costs : Interior.CostComparison S c F (1 / 8) C k (-(n * (a + T))) (n * T)
    ((round (root n ^ 2 * z) : ℤ) : ℝ) u X
  scale_pos : ∀ t, 0 < t → 0 < S.B t
  hn : 1 ≤ n
  hη : 0 < η
  hηT : η ≤ T
  hM : 0 ≤ M
  hu : 1 ≤ u
  hC : 1 ≤ C
  hFC : 1 ≤ F.C
  hq : 0 ≤ F.q
  hb₁ : 0 < b₁
  hb₂ : 1 ≤ b₂
  hb : 0 < b
  t₀_le : S.t₀ ≤ n * η
  scale : ∀ t, n * η ≤ t → b₁ * root t ≤ S.B t ∧ S.B t ≤ b₂ * root t
  poly : ∀ t, n * η ≤ t → ∀ x, |x| ≤ F.q * t →
    F.Φ t x ≤ F.C * S.B t * (1 + |x| / S.W t) ^ F.m
  floor : ∀ h x : ℝ, 0 < h → b * min (|x| ^ 2 / h) |x| ≤ F.Φ h x

namespace Slab

variable {X : AxisZ} {S : Scales} {F : Shape} {c n a T η M z u C b₁ b₂ b : ℝ} {k : ℕ}

lemma T_pos (r : Slab X S F c n a T η M z u C b₁ b₂ b k) : 0 < T := r.hη.trans_le r.hηT

lemma root_ge (r : Slab X S F c n a T η M z u C b₁ b₂ b k) : 1 ≤ root n := by
  have := root_mono zero_le_one r.hn
  rwa [root, Real.one_rpow] at this

/-- The budget is at most a constant times 1 + u. -/
lemma allowance_le (r : Slab X S F c n a T η M z u C b₁ b₂ b k) {h : ℝ} (hh : n * η ≤ h)
    {i j : ℤ} (hij : min |(j : ℝ) - root n ^ 2 * z| |(i : ℝ) - root n ^ 2 * z| ≤
      M * root n ^ 2) :
    0 ≤ Interior.allowance S (n * T) ((round (root n ^ 2 * z) : ℤ) : ℝ) u h j i ∧
    Interior.allowance S (n * T) ((round (root n ^ 2 * z) : ℤ) : ℝ) u h j i ≤
      (1 + slabLog η T M b₁) * (1 + u) := by
  have hT := r.T_pos
  have hη := r.hη
  have hM := r.hM
  have hb₁ := r.hb₁
  have n0 : 0 < n := one_pos.trans_le r.hn
  have hr := r.root_ge
  have rT := root_pos hT
  set y : ℝ := ((round (root n ^ 2 * z) : ℤ) : ℝ) with hy
  have near : |root n ^ 2 * z - y| ≤ 1 / 2 := abs_sub_round _
  have nT : n * η ≤ n * T := mul_le_mul_of_nonneg_left r.hηT n0.le
  have W1 : (b₁ * (root n * root T)) ^ 2 ≤ S.errW (n * T) := by
    rw [Scales.errW, max_eq_right (r.t₀_le.trans nT), Scales.W, width, ← root_mul n0.le hT.le]
    exact pow_le_pow_left₀ (by have := root_nonneg (mul_nonneg n0.le hT.le); positivity)
      (r.scale _ nT).1 2
  have W0 : 0 < (b₁ * (root n * root T)) ^ 2 := by positivity
  have m1 : min |(j : ℝ) - y| |(i : ℝ) - y| ≤ (M + 1) * root n ^ 2 := by
    have one : 1 ≤ root n ^ 2 := one_le_pow₀ hr
    have tr (x : ℝ) : |x - y| ≤ |x - root n ^ 2 * z| + 1 / 2 := by
      have := abs_sub_le x (root n ^ 2 * z) y
      linarith
    rcases min_le_iff.1 hij with h1 | h1
    · exact (min_le_left _ _).trans (by linarith [tr j])
    · exact (min_le_right _ _).trans (by linarith [tr i])
  have m0 : 0 ≤ min |(j : ℝ) - y| |(i : ℝ) - y| / S.errW (n * T) :=
    div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (W0.le.trans W1)
  have m2 : min |(j : ℝ) - y| |(i : ℝ) - y| / S.errW (n * T) ≤
      (M + 1) / (b₁ ^ 2 * root T ^ 2) := by
    calc _ ≤ (M + 1) * root n ^ 2 / (b₁ * (root n * root T)) ^ 2 :=
          div_le_div₀ (by positivity) m1 W0 W1
      _ = _ := by field_simp
  have l0 : 0 ≤ n * T / max 1 h := by positivity
  have l1 : n * T / max 1 h ≤ T / η := by
    calc _ ≤ n * T / (n * η) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hh.trans (le_max_right _ _))
      _ = _ := by field_simp
  have g1 := Real.log_le_log (by linarith) (add_le_add_right l1 2)
  have g2 := Real.log_le_log (by linarith) (add_le_add_right m2 2)
  have g3 := Real.log_nonneg (show 1 ≤ 2 + n * T / max 1 h by linarith)
  have g4 := Real.log_nonneg
    (show 1 ≤ 2 + min |(j : ℝ) - y| |(i : ℝ) - y| / S.errW (n * T) by linarith)
  have hu := r.hu
  have Q0 := slabLog_nonneg (b₁ := b₁) hη hT hM
  have := mul_nonneg Q0 (show 0 ≤ u by linarith)
  unfold Interior.allowance
  refine ⟨by linarith, ?_⟩
  unfold slabLog at *
  linarith

/-- The scale at a duration in the slab. -/
lemma scale_le (r : Slab X S F c n a T η M z u C b₁ b₂ b k) {h : ℝ} (hh : n * η ≤ h)
    (h' : h ≤ n * T) : 0 ≤ S.B h ∧ S.B h ≤ b₂ * root T * root n := by
  have n0 : 0 < n := one_pos.trans_le r.hn
  have h0 : 0 < h := (mul_pos n0 r.hη).trans_le hh
  refine ⟨(r.scale_pos h h0).le, (r.scale h hh).2.trans ?_⟩
  have := mul_le_mul_of_nonneg_left (root_mono h0.le h') (show 0 ≤ b₂ by linarith [r.hb₂])
  rw [root_mul n0.le r.T_pos.le] at this
  linarith

/-- The error of the cost comparison. -/
lemma error_le (r : Slab X S F c n a T η M z u C b₁ b₂ b k) {h A : ℝ} (hh : n * η ≤ h)
    (h' : h ≤ n * T) (A0 : 0 ≤ A) (hA : A ≤ (1 + slabLog η T M b₁) * (1 + u)) :
    C * S.errB h * A ^ k ≤
      root n * (C * (b₂ * root T) * (1 + slabLog η T M b₁) ^ k * (1 + u) ^ k) := by
  obtain ⟨B0, B1⟩ := r.scale_le hh h'
  rw [Scales.errB, max_eq_right (r.t₀_le.trans hh)]
  have hC := r.hC
  have := root_nonneg r.T_pos.le
  have := r.root_ge
  have := r.hb₂
  calc C * S.B h * A ^ k ≤ C * (b₂ * root T * root n) * ((1 + slabLog η T M b₁) * (1 + u)) ^ k :=
        mul_le_mul (mul_le_mul_of_nonneg_left B1 (by linarith)) (pow_le_pow_left₀ A0 hA k)
          (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The physical form of the slab conditions. -/
lemma cuts (r : Slab X S F c n a T η M z u C b₁ b₂ b k) {s t : ℝ} (h1 : a ≤ s)
    (h2 : t ≤ a + T) (h3 : η ≤ t - s) :
    -(n * (a + T)) ≤ time (before (-(n * t))) ∧
      time (before (-(n * s))) ≤ -(n * (a + T)) + n * T ∧
      time (before (-(n * t))) < time (before (-(n * s))) ∧ n * η ≤ n * t - n * s ∧
      n * t - n * s ≤ n * T := by
  have n0 : 0 < n := one_pos.trans_le r.hn
  have a1 := mul_le_mul_of_nonneg_left h1 n0.le
  have a2 := mul_le_mul_of_nonneg_left h2 n0.le
  have a3 := mul_le_mul_of_nonneg_left h3 n0.le
  have a4 := mul_pos n0 r.hη
  rw [time_before, time_before]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma near_center (hn : 0 < n) {x : ℤ} (h : |x / n ^ (2 / 3 : ℝ) - z| ≤ M) :
    |(x : ℝ) - root n ^ 2 * z| ≤ M * root n ^ 2 := by
  have p : 0 < root n ^ 2 := by have := root_pos hn; positivity
  rw [root_sq hn.le, show (x : ℝ) / root n ^ 2 - z = (x - root n ^ 2 * z) / root n ^ 2 by
    rw [sub_div, mul_div_cancel_left₀ _ p.ne'], abs_div, abs_of_pos p, div_le_iff₀ p] at h
  exact h

/-- The first line of E:goe-lattice-1. -/
lemma upper (r : Slab X S F c n a T η M z u C b₁ b₂ b k) :
    UpperBounds X c n a T η M z
      (C * (b₂ * root T) * (1 + slabLog η T M b₁) ^ k * (1 + u) ^ k)
      (7 / 8 * (b * min (1 / T) 1)) := by
  intro s t h1 h2 h3 i j hij w hw
  obtain ⟨p, hp, rfl⟩ := hw
  have hT := r.T_pos
  have n0 : 0 < n := one_pos.trans_le r.hn
  have ρ0 := root_pos n0
  obtain ⟨c1, c2, c3, c4, c5⟩ := r.cuts h1 h2 h3
  have hc := (r.costs _ _ (.inl rfl) (.inl rfl) c1 c2 c3 j i).1 p hp
  rw [time_before, time_before, show -(n * s) - -(n * t) = n * t - n * s by ring] at hc
  set h := n * t - n * s with hh
  have h0 : 0 < h := (mul_pos n0 r.hη).trans_le c4
  obtain ⟨A0, A1⟩ := r.allowance_le c4 (i := i) (j := j) (by
    rcases min_le_iff.1 hij with h | h
    · exact min_le_iff.2 (.inr (near_center n0 h))
    · exact min_le_iff.2 (.inl (near_center n0 h)))
  have hE := r.error_le c4 c5 A0 A1
  have hF := r.floor h ((i : ℝ) - j) h0
  -- the displacement in scaled units
  set d := (j : ℝ) / n ^ (2 / 3 : ℝ) - i / n ^ (2 / 3 : ℝ) with hd
  have e1 : |(i : ℝ) - j| = root n ^ 2 * |d| := by
    rw [hd, root_sq n0.le, ← sub_div, abs_div, abs_of_pos (show 0 < root n ^ 2 by positivity),
      abs_sub_comm]
    field_simp
  have e2 : root n * (min (1 / T) 1 * farCost n d) ≤
      min (|(i : ℝ) - j| ^ 2 / h) |(i : ℝ) - j| := by
    have f0 : 0 ≤ farCost n d := le_min (by positivity) (by positivity)
    have m0 : 0 ≤ min (1 / T) 1 := by positivity
    refine le_min ?_ ?_
    · have q1 : min (1 / T) 1 * farCost n d ≤ 1 / T * |d| ^ 2 :=
        mul_le_mul (min_le_left _ _) (min_le_left _ _) f0 (by positivity)
      calc _ ≤ root n * (1 / T * |d| ^ 2) := mul_le_mul_of_nonneg_left q1 ρ0.le
        _ = (root n ^ 2 * |d|) ^ 2 / (root n ^ 3 * T) := by field_simp
        _ = (root n ^ 2 * |d|) ^ 2 / (n * T) := by rw [root_cube n0.le]
        _ ≤ _ := by rw [e1]; exact div_le_div_of_nonneg_left (by positivity) h0 c5
    · have q1 : min (1 / T) 1 * farCost n d ≤ 1 * (root n * |d|) :=
        mul_le_mul (min_le_right _ _) (min_le_right _ _) f0 zero_le_one
      calc _ ≤ root n * (1 * (root n * |d|)) := mul_le_mul_of_nonneg_left q1 ρ0.le
        _ = _ := by rw [e1]; ring
  have e3 := (mul_le_mul_of_nonneg_left e2 r.hb.le).trans hF
  have e4 := cost_of_ends (c := c) hp
  change _ / root n ≤ _
  rw [div_le_iff₀ ρ0]
  have e5 : (p.reward : ℝ) - c * n * (t - s) = -p.cost c := by rw [e4]; ring
  rw [e5]
  linarith

/-- The second line of E:goe-lattice-1. If the duration is too short for the comparison, the
path that stays at the site is good enough. -/
lemma lower (r : Slab X S F c n a T η M z u C b₁ b₂ b k) :
    LowerBounds X c n a T η M z
      ((9 / 8 * (F.C * (b₂ * root T)) + |c| * (C * (1 + slabLog η T M b₁) ^ k) +
        C * (b₂ * root T) * (1 + slabLog η T M b₁) ^ k) * (1 + u) ^ k) := by
  intro s t h1 h2 h3 j hj
  have hT := r.T_pos
  have n0 : 0 < n := one_pos.trans_le r.hn
  have ρ1 := r.root_ge
  have ρ0 := root_pos n0
  have hC := r.hC
  have hFC := r.hFC
  have hb₂ := r.hb₂
  have rT := root_nonneg hT.le
  have Q0 := slabLog_nonneg (b₁ := b₁) r.hη hT r.hM
  have u1 : 1 ≤ (1 + u) ^ k := one_le_pow₀ (by linarith [r.hu])
  obtain ⟨c1, c2, c3, c4, c5⟩ := r.cuts h1 h2 h3
  have hc := (r.costs _ _ (.inl rfl) (.inl rfl) c1 c2 c3 j j).2
  rw [time_before, time_before, show -(n * s) - -(n * t) = n * t - n * s by ring] at hc
  set h := n * t - n * s with hh
  have h0 : 0 < h := (mul_pos n0 r.hη).trans_le c4
  obtain ⟨A0, A1⟩ := r.allowance_le c4 (i := j) (j := j) (by
    rw [min_self]; exact near_center n0 hj)
  have hE := r.error_le c4 c5 A0 A1
  set A := Interior.allowance S (n * T) ((round (root n ^ 2 * z) : ℤ) : ℝ) u h j j
  have C0 : 0 ≤ C * (1 + slabLog η T M b₁) ^ k := by positivity
  have E0 : 0 ≤ C * (b₂ * root T) * (1 + slabLog η T M b₁) ^ k * (1 + u) ^ k := by positivity
  have G0 : 0 ≤ 9 / 8 * (F.C * (b₂ * root T)) := by positivity
  have V0 : 0 ≤ |c| * (C * (1 + slabLog η T M b₁) ^ k) * (1 + u) ^ k := by positivity
  obtain ⟨p, hp, hpc⟩ : ∃ p, Endpoints X none (before (-(n * t))) (before (-(n * s))) j j p ∧
      p.cost c ≤ root n * ((9 / 8 * (F.C * (b₂ * root T)) +
        |c| * (C * (1 + slabLog η T M b₁) ^ k) +
          C * (b₂ * root T) * (1 + slabLog η T M b₁) ^ k) * (1 + u) ^ k) := by
    by_cases hA : C * A ^ k ≤ h
    · obtain ⟨p, hp, hpc⟩ := hc (by rw [sub_self, abs_zero]; have := r.hq; positivity) hA
      refine ⟨p, hp, hpc.trans ?_⟩
      have a1 := r.poly h c4 0 (by rw [abs_zero]; have := r.hq; positivity)
      rw [abs_zero, zero_div, add_zero, one_pow, mul_one] at a1
      have a2 : F.Φ h 0 ≤ F.C * (b₂ * root T * root n) :=
        a1.trans (mul_le_mul_of_nonneg_left (r.scale_le c4 c5).2 (by linarith))
      rw [sub_self]
      have a3 : 9 / 8 * (F.C * (b₂ * root T)) ≤ 9 / 8 * (F.C * (b₂ * root T)) * (1 + u) ^ k :=
        le_mul_of_one_le_right G0 u1
      have a4 := mul_le_mul_of_nonneg_left a3 ρ0.le
      have a5 := mul_nonneg ρ0.le V0
      linarith
    · obtain ⟨p, hp, hpc⟩ := stay r.axis (a := before (-(n * t))) (b := before (-(n * s)))
        (.inl rfl) (.inl rfl) (Intervals.before_le c3.le) j c
      refine ⟨p, hp, hpc.trans ?_⟩
      rw [time_before, time_before, show -(n * s) - -(n * t) = h by rw [hh]; ring]
      have a1 : h ≤ C * ((1 + slabLog η T M b₁) ^ k * (1 + u) ^ k) := by
        rw [← mul_pow]
        exact (not_le.1 hA).le.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A0 A1 k) (by linarith))
      have a2 : c * h ≤ |c| * (C * ((1 + slabLog η T M b₁) ^ k * (1 + u) ^ k)) :=
        mul_le_mul (le_abs_self c) a1 h0.le (abs_nonneg c)
      have a3 := le_mul_of_one_le_left V0 ρ1
      have a4 := mul_nonneg ρ0.le E0
      have a5 : 0 ≤ root n * (9 / 8 * (F.C * (b₂ * root T)) * (1 + u) ^ k) := by positivity
      linarith
  have g := greatest_cut r.search (i := j) (j := j) (s := n * s) (t := n * t) ⟨_, p, hp, rfl⟩
  refine ⟨g, ?_⟩
  have g1 : (p.reward : ℝ) ≤ cutReward X (n * s) (n * t) j j := g.2 ⟨p, hp, rfl⟩
  have g2 := cost_of_ends (c := c) hp
  change _ ≤ _ / root n
  rw [le_div_iff₀ ρ0]
  linarith

end Slab

end TetrominoDeposition.Goe
