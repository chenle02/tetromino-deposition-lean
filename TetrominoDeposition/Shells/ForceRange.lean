/-
Le Chen. A path of bounded cost from a bounded interval stays in a bounded interval, with
its other end free. Book, Chapter 16 (E:tt-modulus).
-/
module

public import TetrominoDeposition.Shells.Intervals.Pieces
public import TetrominoDeposition.Shells.Diameter.SpliceCut

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.ForceRange

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (CostComparison allowance)
open Intervals

variable {S : Scales} {F : Shape} {v : ℝ → ℝ} {B₀ : ℝ}

/-- The size of an anchor at distance r in units of the width. -/
def far (u r : ℝ) : ℝ := u + Real.log (2+r)

lemma far_one {u r : ℝ} (hu : 1 ≤ u) (hr : 0 ≤ r) : 1 ≤ far u r := by
  have := log_nonneg hr
  unfold far; linarith

/-- The lower estimate for every piece in the slab, with an anchor at any
distance. The error grows with a power of the logarithm of that distance. -/
lemma anywhere (f : S.Physical v) (g : F.Valid S v B₀) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 1 ≤ C)
    (k : ℕ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ (a T u r : ℝ) (y : ℤ) (X : AxisZ), 1 ≤ u → 0 ≤ r → S.t₀ ≤ T →
      CostComparison S (v 0) F ε C k a T y u X →
      ∀ p : History, p.Valid X none → a ≤ time p.first → time p.last ≤ a+T →
        min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ r * S.W T →
        (1-ε) * F.Φ p.duration ((p.finish:ℝ)-p.start) - E * far u r^k * S.B T ≤
          p.cost (v 0) := by
  obtain ⟨E₀, hE₀, hb⟩ := budget f k
  have ht0 := f.t₀_pos
  have hbt := f.pos _ ht0
  have hsl := g.slope_pos
  let R := (2*F.slope+2)/S.B S.t₀
  have hR : 0 ≤ R := by positivity
  have hCE : 1 ≤ C*E₀ := one_le_mul_of_one_le_of_one_le hC hE₀
  refine ⟨C*E₀+R, by linarith, ?_⟩
  intro a T u r y X hu hr hT cost p hp ha hb' near
  have hT0 := ht0.trans_le hT
  have hBT := f.pos T hT0
  have hB := f.mono (mem_Ioi.mpr ht0) (mem_Ioi.mpr hT0) hT
  have hL := far_one hu hr
  have hLk : 1 ≤ far u r^k := one_le_pow₀ hL
  rcases (time_mono_of hp).eq_or_lt with he | hlt
  · obtain ⟨hm, hc⟩ := Variables.instant hp he (v 0)
    rw [History.duration, he, sub_self, g.at_zero]
    have h1 : R * S.B S.t₀ = 2*F.slope+2 := div_mul_cancel₀ _ hbt.ne'
    have h2 : R * S.B S.t₀ ≤ (C*E₀+R) * far u r^k * S.B T := by
      refine mul_le_mul ?_ hB hbt.le (by positivity)
      exact (show R ≤ C*E₀+R by linarith).trans (le_mul_of_one_le_right (by linarith) hLk)
    linarith [mul_le_mul_of_nonneg_left hm hsl.le, (abs_le.mp hc).1,
      mul_nonneg hε (mul_nonneg hsl.le (abs_nonneg ((p.finish:ℝ)-p.start)))]
  · have h := (cost p.first p.last hp.1 hp.2.1 ha hb' hlt p.start p.finish).1 p
      ⟨⟨hp, rfl, rfl⟩, rfl, rfl⟩
    refine le_trans (sub_le_sub_left ?_ _) h
    change C * S.errB p.duration * allowance S T y u p.duration p.start p.finish ^ k ≤ _
    have hd : p.duration ≤ T := by
      change time p.last - time p.first ≤ T; linarith
    have hW : 0 < S.W T := f.W_pos hT0
    have hw : S.errW T = S.W T := by rw [Scales.errW, max_eq_right hT]
    have hm0 : 0 ≤ min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| :=
      le_min (abs_nonneg _) (abs_nonneg _)
    have hq : 0 ≤ T / max 1 p.duration :=
      div_nonneg hT0.le (zero_le_one.trans (le_max_left _ _))
    have hl := log_nonneg hq
    have h1 : 0 ≤ allowance S T y u p.duration p.start p.finish := by
      unfold allowance
      rw [hw]
      linarith [log_nonneg (div_nonneg hm0 hW.le)]
    have h2 : allowance S T y u p.duration p.start p.finish ≤
        far u r * (1 + Real.log (2 + T / max 1 p.duration)) := by
      unfold allowance
      rw [hw]
      have h3 : Real.log (2 + min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| / S.W T) ≤ Real.log (2+r) :=
        Real.log_le_log (by positivity) (by linarith [(div_le_iff₀ hW).mpr near])
      have h4 := le_mul_of_one_le_left hl hL
      have h5 : far u r = u + Real.log (2+r) := rfl
      linarith
    have he := f.errB_pos p.duration
    calc _ ≤ C * S.errB p.duration *
          (far u r * (1 + Real.log (2 + T / max 1 p.duration)))^k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 k) (by positivity)
      _ = C * far u r^k * (S.errB p.duration *
          (1 + Real.log (2 + T / max 1 p.duration))^k) := by rw [mul_pow]; ring
      _ ≤ C * far u r^k * (E₀ * S.B T) :=
          mul_le_mul_of_nonneg_left (hb _ T hT hd) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ R * far u r^k * S.B T := by positivity
          linarith

/-- A linear price beats every power of the logarithm. -/
lemma beyond {c G u : ℝ} (hc : 0 < c) (hG : 0 ≤ G) (hu : 1 ≤ u) (k : ℕ) (A H : ℝ) :
    ∃ D : ℝ, A < D ∧ 1 ≤ D ∧ ∀ r, D ≤ r → H + G * far u r^k < c * r := by
  obtain ⟨E, hE, h⟩ := log_power (show (0:ℝ) < 1/2 by norm_num) zero_le_one k
  let K := |H| + G*u^k*E + 1
  have hK : 0 < K := by positivity
  let D := |A| + 1 + (K/c)^2
  have hD : 1 ≤ D := by
    have := abs_nonneg A
    have := sq_nonneg (K/c)
    simp only [D]; linarith
  refine ⟨D, ?_, hD, fun r hr => ?_⟩
  · have := le_abs_self A
    have := sq_nonneg (K/c)
    simp only [D]; linarith
  have hr1 : 1 ≤ r := hD.trans hr
  have hr0 : 0 < r := by linarith
  have h1 : far u r ≤ u * (1 + Real.log (2 + 1*r)) := by
    have := le_mul_of_one_le_left (log_nonneg hr0.le) hu
    rw [one_mul]; unfold far; linarith
  have h2 : far u r^k ≤ u^k * (E * r^(1/2:ℝ)) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (far_one hu hr0.le)) h1 k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (h r hr1) (by positivity)
  rw [← Real.sqrt_eq_rpow] at h2
  have hs : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr1
  have h3 : K/c < Real.sqrt r := by
    apply Real.lt_sqrt_of_sq_lt
    have := abs_nonneg A
    simp only [D] at hr; linarith
  have h4 : K < c * Real.sqrt r := by rwa [div_lt_iff₀' hc] at h3
  calc H + G * far u r^k ≤ |H| * Real.sqrt r + G * (u^k * (E * Real.sqrt r)) :=
        add_le_add ((le_abs_self H).trans (le_mul_of_one_le_right (abs_nonneg H) hs))
          (mul_le_mul_of_nonneg_left h2 hG)
    _ < K * Real.sqrt r := by
        have : 0 < Real.sqrt r := by linarith
        simp only [K]; linarith
    _ ≤ c * Real.sqrt r * Real.sqrt r := by gcongr
    _ = c * r := by rw [mul_assoc, Real.mul_self_sqrt hr0.le]

/-- The first half of E:tt-modulus, for one event of P:tt-cost. The range is
bounded in units W_T by a constant, at every layer of the path. -/
theorem range (f : S.Physical v) (g : F.Valid S v B₀) {ε C u : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (hC : 1 ≤ C) (hu : 1 ≤ u) (k : ℕ) (A H : ℝ) (hA : 0 ≤ A) :
    ∃ D : ℝ, A < D ∧ 1 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ (a : ℝ) (y : ℤ) (X : AxisZ), Cutting X →
      CostComparison S (v 0) F ε C k a T y u X →
      ∀ p : History, p.Valid X none → a ≤ time p.first → time p.last ≤ a+T →
        |(p.start:ℝ)-y| ≤ A * S.W T → p.cost (v 0) ≤ H * S.B T →
        p.Confined none (siteWindow y (D * S.W T)) := by
  obtain ⟨E, hE, low⟩ := anywhere f g hε hC k
  have hFC : 0 < F.C := zero_lt_one.trans_le g.C_ge
  have hc : 0 < 1/(2*F.C) := by positivity
  obtain ⟨D, hAD, hD, far'⟩ := beyond hc (show 0 ≤ 2*E by linarith) hu k (A+1)
    (H + 1/(2*F.C)*A)
  refine ⟨D, by linarith, hD, ?_⟩
  filter_upwards [eventually_ge_atTop S.t₀, g.linear] with T hT lin
  intro a y X cut cost p hp ha hb hs hH c hc'
  have hT0 := f.t₀_pos.trans_le hT
  have hB := f.pos T hT0
  have hW : 0 < S.W T := f.W_pos hT0
  by_contra hout
  have hx : D * S.W T < |(p.site c:ℝ)-y| := not_le.mp hout
  let r := |(p.site c:ℝ)-y| / S.W T
  have hr : |(p.site c:ℝ)-y| = r * S.W T := (div_mul_cancel₀ _ hW.ne').symm
  have hDr : D < r := (lt_div_iff₀ hW).mpr hx
  have hr0 : 0 ≤ r := by linarith
  have h1 := Variables.cut_endpoints cut hp ⟨hp.1, le_rfl, hp.2.2.1⟩ hc' hc'.2.1
  have h2 := Variables.cut_endpoints cut hp hc' ⟨hp.2.1, hp.2.2.1, le_rfl⟩ hc'.2.2
  obtain ⟨⟨v1, a1, b1⟩, s1, e1⟩ := h1
  obtain ⟨⟨v2, a2, b2⟩, s2, e2⟩ := h2
  have hst : p.site p.first = p.start := (Diameter.splice_start cut hp).symm
  rw [hst] at s1
  have m1 := Variables.time_mono hc'.2.1
  have m2 := Variables.time_mono hc'.2.2
  have l1 := low a T u r y X hu hr0 hT cost (p.restrict p.first c) v1 (by rw [a1]; exact ha)
    (by rw [b1]; linarith) (by
      rw [s1, e1]
      exact (min_le_right _ _).trans hr.le)
  have l2 := low a T u r y X hu hr0 hT cost (p.restrict c p.last) v2 (by rw [a2]; linarith)
    (by rw [b2]; exact hb) (by
      rw [s2]
      exact (min_le_left _ _).trans hr.le)
  rw [s1, e1] at l1
  have hd0 : 0 ≤ (p.restrict p.first c).duration := by
    rw [History.duration, a1, b1]; linarith
  have hdT : (p.restrict p.first c).duration ≤ T := by
    rw [History.duration, a1, b1]; linarith
  have h2d : 0 ≤ (p.restrict c p.last).duration := by
    rw [History.duration, a2, b2]; linarith
  have hz : (r-A) * S.W T ≤ |(p.site c:ℝ)-p.start| := by
    have := abs_sub_le (p.site c:ℝ) p.start y
    rw [sub_mul]; linarith
  have hz' : S.W T ≤ |(p.site c:ℝ)-p.start| :=
    le_trans (le_mul_of_one_le_left hW.le (by linarith)) hz
  have h3 : S.B T * (r-A) / F.C ≤ F.Φ (p.restrict p.first c).duration ((p.site c:ℝ)-p.start) := by
    refine le_trans ?_ ((lin _ hz').trans (g.decreasing _ T _ hd0 hdT))
    gcongr
    exact (le_div_iff₀ hW).mpr hz
  have h4 := g.nonneg (p.restrict c p.last).duration
    (((p.restrict c p.last).finish:ℝ)-(p.restrict c p.last).start) h2d
  have h5 : 0 ≤ S.B T * (r-A) / F.C :=
    div_nonneg (mul_nonneg hB.le (by linarith)) hFC.le
  have h6 : 1/2 * (S.B T * (r-A) / F.C) ≤
      (1-ε) * F.Φ (p.restrict p.first c).duration ((p.site c:ℝ)-p.start) :=
    mul_le_mul (by linarith) h3 h5 (by linarith)
  have h7 : 0 ≤ (1-ε) * F.Φ (p.restrict c p.last).duration
      (((p.restrict c p.last).finish:ℝ)-(p.restrict c p.last).start) :=
    mul_nonneg (by linarith) h4
  have h8 := Variables.cost_split cut hp hc' (v 0)
  have h9 := mul_lt_mul_of_pos_right (far' r hDr.le) hB
  have h10 : 1/2 * (S.B T * (r-A) / F.C) = 1/(2*F.C)*r*S.B T - 1/(2*F.C)*A*S.B T := by
    field_simp
  linarith

end TetrominoDeposition.Shells.ForceRange
