/-
Le Chen. The edge chord, module 9: a profile of uniform age, E:power-edge-age. Book, Chapter
14 (inside the proof of L:power-edge-two; setup).

Main statement (physical units: v(u) = v0 + α|u|, M = M_r = K(T) r^{1/16} (`Mr`), f_s = `flat`;
C and r₀ depend on the law and α only; n₀ depends on r and b only, and the bound then holds for
every horizon T ≥ r and all sites; the velocity is the law's velocity `velocity P N (marks ∘ B)`,
the same on Ω and on its film model, so ω may be chosen before Ω):

  theorem edge_age (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
      (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|) :
      ∃ C r₀ : ℝ, 0 < C ∧ ∀ r : Time, r₀ ≤ r → ∀ b : Time, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ T : ℝ, (r:ℝ) ≤ T → ∀ x y : ℤ,
          (∑ k ∈ Finset.range n,
              ∫ ω, |flat N B (b + k * r) x ω - flat N B (b + k * r) y ω| ∂P) / n ≤
            C * Mr P N B (velocity P N (marks ∘ B) 0) T r * (1 + |(x:ℝ) - y| / r)

"Fix r, T with r sufficiently large. Take U uniform on [0,H], independent of the process. For
any fixed b ≥ 0, the profile h(x) = f_{U+b}(x) satisfies, for all large H, E|h(x) − h(y)| ≤ C
M_r (1 + |x − y|/r). The threshold for H may depend on r, T, b. To prove this, integrate the
mean at the two ends of the age interval. Since m_s(0)/s → v, E[f_{U+b+r}(0) − f_{U+b}(0)] →
rv. Evolve h on an independent interval of duration r ... The difference h'(0) − h(Z) − F is
nonnegative. Its mean tends to δ_r, since Z is independent of h and E h(x) is constant in x.
For |x| ≤ r/120, by L:power-edge-pair, with probability at least 1/2 both x and zero connect
to the output with shortfall at most C M_r. On this event, for i = x, 0, (h(i) − h(Z))₊ ≤
h'(0) − h(Z) − F + (F − rv)₊ + C M_r. Average first in h. ... The bound on X_r and δ_r =
o(M_r) prove E:power-edge-age for this distance. Use translation and subdivision for the
rest."

The age. U is not a variable on Ω, and no product space is used. The book uses only the law of
U, so the age is averaged deterministically: U is uniform on the grid {0, r, …, (n−1) r}
(H = n r), and E over U is the average over k < n of the expectation at the fixed age b + k r.
On this grid the two ends of the age interval telescope exactly:
E[h'(0)] − E[h(0)] averaged is (m(b + n r) − m(b))/n → r v0 (`drift_film`, `edge_drift`),
with no measurability in the age. The later interval is the film after b + k r, independent of
the earlier film and with the law of the whole film (`split_film`). "For all large H" is "for
all n ≥ n₀"; n₀ depends on r and b only. The book's |x| ≤ r/120 is |x| ≤ αr/120 in physical
time (reach is Poisson(αr)); the subdivision step is w = ⌊αr/120⌋ ≥ αr/240, which costs the
factor 240/α in C. Constants: C = (240/α)(32 + 8 C_pair), with C_pair from `edge_pair` at
η = 1/4, and δ_r ≤ M_r from `mean_film` at θ = 1.

What the files on paired winners and on the half plane can take (E:power-edge-rewards):
- `edge_age`: at any offset b, in particular b = (n − j) r, the averaged E|h(x) − h(y)|, uniform
  in the sites and in T ≥ r (so random sites independent of the profile integrate against it);
- `edge_drift`: (E f_{b+nr}(0) − E f_b(0))/n → r v0, hence the averaged mean of h'(0) − h(Z) − F
  tends to δ_r;
- on films: `prof`, `prof_shift` (translation in law), `prof_diff`, `prof_sub_add`, `Zw`/`Fw`
  (a measurable flat winner), `age_point` (the pointwise exchange bound), `age_fixed` (one age).
-/
module

public import TetrominoDeposition.Cell.Edge.AgeFixed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### The grid of ages on the film model -/

section Film

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The age b + k r of the grid. -/
def age (b r : Time) (k : ℕ) : Time := b + (k : ℝ≥0) * r

lemma age_succ (b r : Time) (k : ℕ) : age b r k + r = age b r (k + 1) := by
  simp only [age]; push_cast; ring

lemma age_zero (b r : Time) : age b r 0 = b := by simp [age]

/-- The mean absolute difference at the sites d and 0, averaged over the first n grid ages. -/
def ageAvg (ρ : Measure Film) (b r : Time) (n : ℕ) (d : ℤ) : ℝ :=
  (∑ k ∈ range n, ∫ f, |prof (age b r k) d f - prof (age b r k) 0 f| ∂ρ) / n

lemma ageAvg_sub_add (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (b r : Time)
    (n : ℕ) (d e : ℤ) : ageAvg ρ b r n (d + e) ≤ ageAvg ρ b r n d + ageAvg ρ b r n e := by
  unfold ageAvg
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => prof_sub_add hcρ hα _ d e)
    (Nat.cast_nonneg n)

lemma prof_mean_flat (hcρ : MarkedClocks α ρ frames flags) (t : Time) :
    ∫ f, prof t 0 f ∂ρ = ∫ f, scoreFromZero frames (marks ∘ flags) .output 0 0 t f ∂ρ :=
  integral_congr_ae (by filter_upwards [film_ready hcρ] with f hf; exact prof_flat hf t 0)

/-- The two ends of the age interval: since m(s)/s → v0, (m(b + n r) − m(b))/n → r v0. -/
theorem drift_film (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (b : Time) {r : Time}
    (hr : 0 < r) :
    Tendsto (fun n : ℕ => (∫ f, prof (age b r n) 0 f ∂ρ - ∫ f, prof b 0 f ∂ρ) / n) atTop
      (𝓝 ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0)) := by
  set v0 := velocity ρ frames (marks ∘ flags) 0
  have ht : Tendsto (age b r) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_self : cut r n ≤ b + cut r n)) (cut_tendsto hr)
  have hR := (mean_tendsto hcρ hα 0).comp ht
  have hq : Tendsto (fun n : ℕ => (b:ℝ) / n + r) atTop (𝓝 (0 + r)) :=
    (tendsto_const_div_atTop_nhds_zero_nat (b:ℝ)).add tendsto_const_nhds
  have hc : Tendsto (fun n : ℕ => (∫ f, prof b 0 f ∂ρ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlim := (hR.mul hq).sub hc
  rw [zero_add, sub_zero, mul_comm] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hrr : (0:ℝ) < r := hr
  have hage : ((age b r n : Time) : ℝ) = b + n * r := by simp [age]
  have hpos : (0:ℝ) < b + n * r := by positivity
  simp only [Function.comp_apply, meanRatio]
  rw [prof_mean_flat hcρ (age b r n), hage]
  generalize ∫ f, scoreFromZero frames (marks ∘ flags) .output 0 0 (age b r n) f ∂ρ = X
  generalize ∫ f, prof b 0 f ∂ρ = Y
  field_simp

lemma twoJoin_half (hcρ : MarkedClocks α ρ frames flags) {v0 C M : ℝ} {r : Time} {x : ℤ}
    (h1 : 1 - 1 / 4 ≤ ρ.real {G | ∃ q : ℤ, passage (frames G) (marks (flags G)) 0 r x 0 = ↑q ∧
      (r:ℝ) * v0 - C * M ≤ q})
    (h0 : 1 - 1 / 4 ≤ ρ.real {G | ∃ q : ℤ, passage (frames G) (marks (flags G)) 0 r 0 0 = ↑q ∧
      (r:ℝ) * v0 - C * M ≤ q}) :
    1 / 2 ≤ ρ.real (twoJoin v0 C M r x) := by
  have c1 := joinSet_compl hcρ (by norm_num) h1
  have c0 := joinSet_compl hcρ (by norm_num) h0
  have hc : ρ (twoJoin v0 C M r x)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    rw [twoJoin, Set.compl_inter]
    refine (measure_union_le _ _).trans ?_
    calc _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add c1 c0
      _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hr := ENNReal.toReal_le_of_le_ofReal (by norm_num) hc
  rw [← measureReal_def, probReal_compl_eq_one_sub (twoJoin_meas v0 C M r x)] at hr
  linarith

lemma tele_sum (a : ℕ → ℝ) (c K : ℝ) (n : ℕ) :
    ∑ k ∈ range n, (8 * (a (k + 1) - a k - c) + K) = 8 * (a n - a 0) + n * (K - 8 * c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The near sites |d| ≤ αr/120, averaged over the grid ages. -/
theorem near_film (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|) :
    ∃ K r₀ : ℝ, 0 < K ∧ 1 ≤ r₀ ∧ ∀ r : Time, r₀ ≤ r → ∀ b : Time, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ T : ℝ, (r:ℝ) ≤ T → ∀ d : ℤ, |(d:ℝ)| ≤ α * r / 120 →
        ageAvg ρ b r n d ≤
          K * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r := by
  set v0 := velocity ρ frames (marks ∘ flags) 0
  obtain ⟨Cp, r₁, hCp, hpair⟩ := edge_pair hcρ hα hedge (η := 1 / 4) (by norm_num)
  obtain ⟨r₂, hmean⟩ := mean_film hcρ hα hedge (θ := 1) one_pos
  refine ⟨32 + 8 * Cp, max (max r₁ r₂) 1, by positivity, le_max_right _ _, fun r hr b => ?_⟩
  have hr1 : 1 ≤ (r:ℝ) := (le_max_right _ _).trans hr
  have hrr₁ : r₁ ≤ (r:ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrr₂ : r₂ ≤ (r:ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrpos : 0 < r := by
    have : (0:ℝ) < r := by linarith
    exact_mod_cast this
  have hev := Filter.Tendsto.eventually_le_const (u := (r:ℝ) * v0 + 1) (by linarith)
    (drift_film hcρ hα b hrpos)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨n₀, fun n hn T hrT d hd => ?_⟩
  have hdrift := hn₀ n hn
  set M := Mr ρ frames flags v0 T r
  have hM : 0 < M := Mr_pos (by linarith)
  have hM1 : 1 ≤ M := by
    have hK : 1 ≤ Kh ρ frames flags v0 T := le_max_left _ _
    have hp : 1 ≤ (r:ℝ) ^ ae := Real.one_le_rpow hr1 (by norm_num [ae])
    calc (1:ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ Kh ρ frames flags v0 T * (r:ℝ) ^ ae := mul_le_mul hK hp zero_le_one (by linarith)
  have hJ : 1 / 2 ≤ ρ.real (twoJoin v0 Cp M r d) :=
    twoJoin_half hcρ (hpair r hrr₁ T hrT d hd)
      (hpair r hrr₁ T hrT 0 (by simp only [Int.cast_zero, abs_zero]; positivity))
  set a : ℕ → ℝ := fun k => ∫ f, prof (age b r k) 0 f ∂ρ
  set mr := ∫ f, prof r 0 f ∂ρ
  have hk : ∀ k ∈ range n, ∫ f, |prof (age b r k) d f - prof (age b r k) 0 f| ∂ρ ≤
      8 * (a (k + 1) - a k - mr) + (16 + 8 * Cp) * M := by
    intro k _
    have h := age_fixed hcρ hα (age b r k) hr1 hrT hCp.le hJ
    rwa [age_succ] at h
  have hsum := sum_le_sum hk
  rw [tele_sum] at hsum
  have hmr : (r:ℝ) * v0 - M ≤ mr := by
    have h := hmean r hrr₂ T hrT
    have e : ∫ f, prof r 0 f ∂ρ = ∫ f, flat frames flags r 0 f ∂ρ := prof_mean_flat hcρ r
    rw [← e] at h
    linarith
  have ha0 : a 0 = ∫ f, prof b 0 f ∂ρ := by simp only [a, age_zero]
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · simp only [ageAvg, h0, range_zero, sum_empty, Nat.cast_zero, div_zero]
    positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hnpos
  have hdr : (a n - a 0) / n ≤ (r:ℝ) * v0 + 1 := by rw [ha0]; exact hdrift
  have hdr' : a n - a 0 ≤ n * ((r:ℝ) * v0 + 1) := by
    rw [div_le_iff₀ hn'] at hdr; linarith
  unfold ageAvg
  rw [div_le_iff₀ hn']
  have hfin : 8 * (a n - a 0) + n * ((16 + 8 * Cp) * M - 8 * mr) ≤ (32 + 8 * Cp) * M * n := by
    have e1 : 8 * (a n - a 0) ≤ 8 * (n * ((r:ℝ) * v0 + 1)) := by linarith
    have e2 : (n:ℝ) * ((16 + 8 * Cp) * M - 8 * mr) ≤
        n * ((16 + 8 * Cp) * M - 8 * ((r:ℝ) * v0 - M)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn'.le
    have e3 : 8 * (n * ((r:ℝ) * v0 + 1)) + n * ((16 + 8 * Cp) * M - 8 * ((r:ℝ) * v0 - M)) =
        n * (8 + (24 + 8 * Cp) * M) := by ring
    have e4 : (n:ℝ) * (8 + (24 + 8 * Cp) * M) ≤ (32 + 8 * Cp) * M * n := by nlinarith
    linarith
  linarith

/-- Subdivision: a subadditive function of the distance, bounded by K on the near
distances, is at most (m + 1) K up to m + 1 steps. -/
lemma subdiv {A : ℤ → ℝ} (hsub : ∀ d e, A (d + e) ≤ A d + A e) {w : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hnear : ∀ d : ℤ, d.natAbs ≤ w → A d ≤ K) :
    ∀ m : ℕ, ∀ d : ℤ, d.natAbs ≤ (m + 1) * w → A d ≤ (m + 1) * K := by
  intro m
  induction m with
  | zero => intro d hd; simpa using hnear d (by simpa using hd)
  | succ m ih =>
    intro d hd
    have hmK : 0 ≤ ((m:ℝ) + 1) * K := by positivity
    push_cast
    by_cases hw : d.natAbs ≤ w
    · have := hnear d hw; nlinarith
    · have hd' : d.natAbs ≤ (m + 1) * w + w := by
        have e : (m + 1 + 1) * w = (m + 1) * w + w := by ring
        rw [e] at hd; exact hd
      have hww : ((w:ℤ)).natAbs ≤ w := by simp
      have hww' : (-(w:ℤ)).natAbs ≤ w := by simp
      rcases le_or_gt 0 d with h0 | h0
      · have h1 : (d - w).natAbs ≤ (m + 1) * w := by
          generalize (m + 1) * w = P at hd' ⊢; omega
        have h2 := hsub (d - w) w
        rw [sub_add_cancel] at h2
        have h3 := ih (d - w) h1
        have h4 := hnear w hww
        linarith
      · have h1 : (d + w).natAbs ≤ (m + 1) * w := by
          generalize (m + 1) * w = P at hd' ⊢; omega
        have h2 := hsub (d + w) (-w)
        rw [add_neg_cancel_right] at h2
        have h3 := ih (d + w) h1
        have h4 := hnear (-w) hww'
        linarith

/-- E:power-edge-age on the film model. -/
theorem age_film (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|) :
    ∃ C r₀ : ℝ, 0 < C ∧ ∀ r : Time, r₀ ≤ r → ∀ b : Time, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ T : ℝ, (r:ℝ) ≤ T → ∀ x y : ℤ,
        (∑ k ∈ range n, ∫ f, |prof (age b r k) x f - prof (age b r k) y f| ∂ρ) / n ≤
          C * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r *
            (1 + |(x:ℝ) - y| / r) := by
  set v0 := velocity ρ frames (marks ∘ flags) 0
  obtain ⟨K, r₁, hK, hr₁, hnear⟩ := near_film hcρ hα hedge
  have hα1 : (α:ℝ) ≤ 1 := α.2.2
  have h240 : 1 ≤ 240 / (α:ℝ) := by rw [le_div_iff₀ hα]; linarith
  refine ⟨240 / α * K, max r₁ (240 / α), by positivity, fun r hr b => ?_⟩
  have hrr₁ : r₁ ≤ (r:ℝ) := (le_max_left _ _).trans hr
  have hr240 : 240 / (α:ℝ) ≤ r := (le_max_right _ _).trans hr
  obtain ⟨n₀, hn₀⟩ := hnear r hrr₁ b
  refine ⟨n₀, fun n hn T hrT x y => ?_⟩
  set M := Mr ρ frames flags v0 T r
  have hM : 0 < M := Mr_pos (by linarith)
  have hrpos : (0:ℝ) < r := by linarith
  have hαr : 240 ≤ (α:ℝ) * r := by rwa [div_le_iff₀ hα, mul_comm] at hr240
  set w : ℕ := ⌊(α:ℝ) * r / 120⌋₊ with hwdef
  have hwlt : (α:ℝ) * r / 120 < w + 1 := Nat.lt_floor_add_one _
  have hw1 : (α:ℝ) * r / 240 ≤ w := by linarith
  have hwr : (w:ℝ) ≤ α * r / 120 := Nat.floor_le (by positivity)
  have hwpos : 0 < w := by
    have : (0:ℝ) < w := by linarith
    exact_mod_cast this
  have hnear' : ∀ d : ℤ, d.natAbs ≤ w → ageAvg ρ b r n d ≤ K * M := by
    intro d hd
    refine hn₀ n hn T hrT d ?_
    have h : |(d:ℝ)| ≤ w := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hd
    exact h.trans hwr
  set d : ℤ := x - y with hddef
  have hlt := Nat.lt_div_mul_add (a := d.natAbs) hwpos
  set m : ℕ := d.natAbs / w
  have hdm : d.natAbs ≤ (m + 1) * w := by
    rw [add_mul, one_mul]; omega
  have hA := subdiv (ageAvg_sub_add hcρ hα b r n) (mul_nonneg hK.le hM.le) hnear' m d hdm
  have hL : (∑ k ∈ range n, ∫ f, |prof (age b r k) x f - prof (age b r k) y f| ∂ρ) / n =
      ageAvg ρ b r n d := by
    unfold ageAvg
    congr 1
    exact sum_congr rfl fun k _ => prof_diff hcρ _ x y
  rw [hL]
  refine hA.trans ?_
  have hdabs : |(x:ℝ) - y| = |(d:ℝ)| := by rw [hddef]; push_cast; rfl
  have hm : (m:ℝ) ≤ |(d:ℝ)| / w := by
    have h := Nat.cast_div_le (α := ℝ) (m := d.natAbs) (n := w)
    rwa [Nat.cast_natAbs, Int.cast_abs] at h
  have hdw : |(d:ℝ)| / w ≤ 240 / α * (|(d:ℝ)| / r) := by
    have hpos : (0:ℝ) < α * r / 240 := by positivity
    calc |(d:ℝ)| / w ≤ |(d:ℝ)| / (α * r / 240) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hpos hw1
      _ = 240 / α * (|(d:ℝ)| / r) := by field_simp
  have hm1 : (m:ℝ) + 1 ≤ 240 / α * (1 + |(x:ℝ) - y| / r) := by
    rw [hdabs, mul_add, mul_one]; linarith
  calc ((m:ℝ) + 1) * (K * M) ≤ 240 / α * (1 + |(x:ℝ) - y| / r) * (K * M) :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
    _ = 240 / α * K * M * (1 + |(x:ℝ) - y| / r) := by ring

end Film

/-! ### On Ω -/

section Omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}

omit [IsProbabilityMeasure P] in
/-- The mean absolute difference of the flat score is the same on Ω and on the film model. -/
lemma abs_model (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) (t : Time) (x y : ℤ) :
    ∫ ω, |flat N B t x ω - flat N B t y ω| ∂P =
      ∫ f, |prof t x f - prof t y f| ∂ρ := by
  refine (record_integral hg htape (fun n m => |lineScore n m x (initialWindow t) .output 0 -
      lineScore n m y (initialWindow t) .output 0|) (continuous_abs.measurable.comp_aemeasurable
      ((flat_aemeas hcρ t x).sub (flat_aemeas hcρ t y))).aestronglyMeasurable).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [film_ready hcρ] with f hf
  rw [prof_flat hf, prof_flat hf]
  rfl

/-- E:power-edge-age, in physical units, with the age uniform on the grid {b, b + r, …, b + (n −
1) r}: for all large n, uniformly in the horizon T ≥ r and in the sites, the averaged
E|f_{U+b}(x) − f_{U+b}(y)| is at most C M_r (1 + |x − y|/r). -/
theorem edge_age (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|) :
    ∃ C r₀ : ℝ, 0 < C ∧ ∀ r : Time, r₀ ≤ r → ∀ b : Time, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ T : ℝ, (r:ℝ) ≤ T → ∀ x y : ℤ,
        (∑ k ∈ Finset.range n,
            ∫ ω, |flat N B (b + k * r) x ω - flat N B (b + k * r) y ω| ∂P) / n ≤
          C * Mr P N B (velocity P N (marks ∘ B) 0) T r * (1 + |(x:ℝ) - y| / r) := by
  obtain ⟨ρ, hρ, hcρ, g, hg, htape⟩ := build_model hc
  have hv := velocity_model hc hcρ
  have hedgeρ : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u| := by
    intro u; rw [← hv]; exact hedge u
  obtain ⟨C, r₀, hC, h⟩ := age_film hcρ hα hedgeρ
  refine ⟨C, r₀, hC, fun r hr b => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h r hr b
  refine ⟨n₀, fun n hn T hrT x y => ?_⟩
  have e : ∀ k ∈ range n, ∫ ω, |flat N B (b + k * r) x ω - flat N B (b + k * r) y ω| ∂P =
      ∫ f, |prof (age b r k) x f - prof (age b r k) y f| ∂ρ :=
    fun k _ => abs_model hcρ hg htape (age b r k) x y
  rw [sum_congr rfl e, hv, Mr_model hcρ hg htape]
  exact hn₀ n hn T hrT x y

/-- The two ends of the age interval on Ω: (E f_{b+nr}(0) − E f_b(0))/n → r v0. Hence the mean of
h'(0) − h(Z) − F, averaged over the grid ages, tends to δ_r. -/
theorem edge_drift (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (b : Time) {r : Time}
    (hr : 0 < r) :
    Tendsto (fun n : ℕ => (∫ ω, flat N B (b + n * r) 0 ω ∂P - ∫ ω, flat N B b 0 ω ∂P) / n)
      atTop (𝓝 ((r:ℝ) * velocity P N (marks ∘ B) 0)) := by
  obtain ⟨ρ, hρ, hcρ, g, hg, htape⟩ := build_model hc
  have hv := velocity_model hc hcρ
  have e : ∀ t : Time, ∫ ω, flat N B t 0 ω ∂P = ∫ f, prof t 0 f ∂ρ := by
    intro t
    rw [flat_mean_model hcρ hg htape]
    refine integral_congr_ae ?_
    filter_upwards [film_ready hcρ] with f hf
    exact (prof_flat hf t 0).symm
  have h := drift_film hcρ hα b hr
  rw [hv]
  refine h.congr fun n => ?_
  rw [e, e]
  rfl

end Omega

end TetrominoDeposition.Cell.Edge
