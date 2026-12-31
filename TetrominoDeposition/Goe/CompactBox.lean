/-
Le Chen. T:goe-flat, L:goe-compact, step 2: the bound and the modulus of the rewards at actual cuts,
from P:tt-cost and L:tt-ordinary. First on one realization, then the event and the constants. Book,
Chapter 18 (E:goe-box-bound and E:goe-compact-4).
-/
module

public import TetrominoDeposition.Goe.CompactScale
import TetrominoDeposition.Shells.LineInput.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Shells.Variables

universe u

lemma mem_box {n M η s t : ℝ} {i j : ℤ} (hn : 0 < n)
    (h : latticePoint n s t i j ∈ spaceTimeBox M η) :
    |s| ≤ M ∧ |t| ≤ M ∧ η ≤ t - s ∧ |(i : ℝ)| ≤ M * root n ^ 2 ∧ |(j : ℝ)| ≤ M * root n ^ 2 := by
  have p : 0 < n ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn _
  have h1 : |(i : ℝ) / n ^ (2 / 3 : ℝ)| ≤ M := h.1 1
  have h3 : |(j : ℝ) / n ^ (2 / 3 : ℝ)| ≤ M := h.1 3
  rw [abs_div, abs_of_pos p, div_le_iff₀ p, root_sq hn.le] at h1 h3
  exact ⟨h.1 0, h.1 2, h.2, h1, h3⟩

/-- The logarithmic budget at step δ. -/
def budget (M K u δ : ℝ) : ℝ := u + Real.log (2 + 2 * M / δ) + Real.log (2 + K)

lemma one_le_budget {M K u δ : ℝ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hu : 1 ≤ u) (hδ : 0 < δ) :
    1 ≤ budget M K u δ := by
  have : 0 ≤ 2 * M / δ := by positivity
  have := Real.log_nonneg (show 1 ≤ 2 + 2 * M / δ by linarith)
  have := Real.log_nonneg (show 1 ≤ 2 + K by linarith)
  unfold budget; linarith

/-- The constant of the modulus on one realization. -/
def replaceCost (F : Shape) (b₁ b₂ C₂ Λ L : ℝ) (k₂ : ℕ) : ℝ :=
  4 * b₂ * Λ + 2 * (9 / 8 * F.C * (2 * b₂) * (1 + (4 * b₂ ^ 2 * Λ + 1) / b₁ ^ 2) ^ F.m +
    C₂ * (2 * b₂) * L ^ k₂)

/-- What is used on one realization at one n, for the step a = nδ. -/
structure Ready (X : AxisZ) (S : Scales) (F : Shape) (c n M η δ u K C₁ C₂ b₁ b₂ : ℝ)
    (k₁ m₁ k₂ : ℕ) : Prop where
  cutting : Cutting X
  intervals : Controlled S c K C₁ k₁ m₁ (-(n * M)) (2 * (n * M)) 0 u X
  costs : Interior.CostComparison S c F (1 / 8) C₂ k₂ (-(n * M)) (2 * (n * M)) ((0 : ℤ) : ℝ) u X
  scale_pos : ∀ t, 0 < t → 0 < S.B t
  hn : 0 < n
  hM : 1 ≤ M
  hu : 1 ≤ u
  hK : 1 ≤ K
  hC₁ : 1 ≤ C₁
  hC₂ : 1 ≤ C₂
  hFC : 1 ≤ F.C
  hq : 0 ≤ F.q
  hb₁ : 0 < b₁
  hb₂ : 1 ≤ b₂
  hδ : 0 < δ
  hδη : 4 * δ ≤ η
  hη : η ≤ 1
  hKb : 2 * M ≤ K * (b₁ ^ 2 * root η ^ 2)
  one_le : 1 ≤ n * δ
  t₀_le : S.t₀ ≤ n * δ
  scale : ∀ t, n * δ ≤ t → b₁ * root t ≤ S.B t ∧ S.B t ≤ b₂ * root t
  poly : ∀ t, n * δ ≤ t → ∀ x, |x| ≤ F.q * t →
    F.Φ t x ≤ F.C * S.B t * (1 + |x| / S.W t) ^ F.m
  size₁ : C₁ * budget M K u δ ^ m₁ ≤ n * δ
  size₂ : C₂ * budget M K u δ ^ k₂ ≤ n * δ
  cone : (4 * b₂ ^ 2 * (C₁ * budget M K u δ ^ k₁) + 1) * root (n * δ) ^ 2 ≤ F.q * (n * δ)

namespace Ready

variable {X : AxisZ} {S : Scales} {F : Shape} {c n M η δ u K C₁ C₂ b₁ b₂ : ℝ} {k₁ m₁ k₂ : ℕ}

lemma eta_pos (r : Ready X S F c n M η δ u K C₁ C₂ b₁ b₂ k₁ m₁ k₂) : 0 < η := by
  linarith [r.hδ, r.hδη]

lemma width_ge (r : Ready X S F c n M η δ u K C₁ C₂ b₁ b₂ k₁ m₁ k₂) {t : ℝ} (h : n * η ≤ t) :
    2 * M * root n ^ 2 ≤ K * S.W t := by
  have hn := r.hn
  have hη := r.eta_pos
  have hb := r.hb₁
  have h0 : n * δ ≤ t := (mul_le_mul_of_nonneg_left (by linarith [r.hδ, r.hδη]) hn.le).trans h
  have h1 : b₁ * (root n * root η) ≤ S.B t := by
    rw [← root_mul hn.le hη.le]
    exact (mul_le_mul_of_nonneg_left (root_mono (by positivity) h) hb.le).trans (r.scale t h0).1
  have h2 : (b₁ * (root n * root η)) ^ 2 ≤ S.W t :=
    pow_le_pow_left₀ (by have := root_nonneg hn.le; have := root_nonneg hη.le; positivity) h1 2
  calc 2 * M * root n ^ 2 ≤ K * (b₁ ^ 2 * root η ^ 2) * root n ^ 2 :=
        mul_le_mul_of_nonneg_right r.hKb (by positivity)
    _ = K * (b₁ * (root n * root η)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith [r.hK])

/-- The least cost path of a pair in the box, for a step σ between δ and η. -/
lemma optimal (r : Ready X S F c n M η δ u K C₁ C₂ b₁ b₂ k₁ m₁ k₂) {σ : ℝ} (h1 : δ ≤ σ)
    (h2 : σ ≤ η) {s t : ℝ} {i j : ℤ} (h : latticePoint n s t i j ∈ spaceTimeBox M η) :
    ∃ p, Optimal X c (n * s) (n * t) i j p ∧
      |p.cost c| ≤ C₁ * budget M K u σ ^ k₁ * S.B (n * t - n * s) ∧
      Diameter.RangeCost S c (n * σ) (C₁ * budget M K u σ ^ k₁) p := by
  have hn := r.hn
  have hM := r.hM
  have hσ : 0 < σ := r.hδ.trans_le h1
  obtain ⟨a1, a2, a3, a4, a5⟩ := mem_box hn h
  rw [abs_le] at a1 a2
  have e : 2 * (n * M) / (n * σ) = 2 * M / σ := by field_simp
  have hle : n * δ ≤ n * σ := mul_le_mul_of_nonneg_left h1 hn.le
  have hb : budget M K u σ ≤ budget M K u δ := by
    unfold budget
    have := div_le_div_of_nonneg_left (show 0 ≤ 2 * M by linarith) r.hδ h1
    have := Real.log_le_log (by positivity) (add_le_add_right this 2)
    linarith
  have hb1 := one_le_budget r.hM r.hK r.hu hσ
  have hq : n * η ≤ n * t - n * s := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left a3 hn.le
  have hT : n * η ≤ 2 * (n * M) := by
    have := mul_le_mul_of_nonneg_left (show η ≤ 2 * M by linarith [r.hη]) hn.le
    linarith
  have hsq : 0 ≤ M * root n ^ 2 := by positivity
  have key := optimal_of (hi := n * M) (T := 2 * (n * M)) (a := n * σ) (s := n * s) (t := n * t)
    (i := i) (j := j) r.intervals r.hK (r.t₀_le.trans hle)
  rw [e] at key
  refine key ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hb m₁)
      (by linarith [r.hC₁])).trans (r.size₁.trans hle)
  · have := mul_le_mul_of_nonneg_left a1.1 hn.le; linarith
  · exact mul_le_mul_of_nonneg_left a2.2 hn.le
  · exact (mul_le_mul_of_nonneg_left h2 hn.le).trans hq
  · exact (r.scale_pos _ (by positivity)).le
  · have := r.width_ge hT
    linarith
  · have := r.width_ge hq
    calc |(i : ℝ) - j| ≤ |(i : ℝ)| + |(j : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith

lemma bounded (r : Ready X S F c n M η δ u K C₁ C₂ b₁ b₂ k₁ m₁ k₂) :
    BoxBounded X c n M η (C₁ * budget M K u η ^ k₁ * (b₂ * root (2 * M))) := by
  intro s t i j h
  have hn := r.hn
  have hM := r.hM
  have hη := r.eta_pos
  have hle : δ ≤ η := by linarith [r.hδ, r.hδη]
  obtain ⟨p, hp, hc, -⟩ := r.optimal hle le_rfl h
  refine ⟨hp.value ▸ hp.greatest, ?_⟩
  obtain ⟨a1, a2, a3, -, -⟩ := mem_box hn h
  rw [abs_le] at a1 a2
  have hq : n * δ ≤ n * t - n * s := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hle.trans a3) hn.le
  have q0 : 0 < n * t - n * s := (mul_pos hn r.hδ).trans_le hq
  have hB : S.B (n * t - n * s) ≤ b₂ * root (2 * M) * root n := by
    have h1 : root (n * t - n * s) ≤ root (2 * M) * root n := by
      rw [← root_mul (by linarith) hn.le]
      refine root_mono q0.le ?_
      have := mul_le_mul_of_nonneg_left (show t - s ≤ 2 * M by linarith) hn.le
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b₂ by linarith [r.hb₂])
    linarith [(r.scale _ hq).2]
  have hL := one_le_budget r.hM r.hK r.hu hη
  have hC := r.hC₁
  rw [hp.rescaled, abs_div, abs_neg]
  change _ / |root n| ≤ _
  rw [abs_of_pos (root_pos hn), div_le_iff₀ (root_pos hn)]
  calc |p.cost c| ≤ _ := hc
    _ ≤ C₁ * budget M K u η ^ k₁ * (b₂ * root (2 * M) * root n) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

/-- One direction of the modulus: the old path with new ends competes at the new pair. -/
lemma one_side (r : Ready X S F c n M η δ u K C₁ C₂ b₁ b₂ k₁ m₁ k₂) {s t s' t' : ℝ}
    {i j i' j' : ℤ} (h : latticePoint n s t i j ∈ spaceTimeBox M η)
    (h' : latticePoint n s' t' i' j' ∈ spaceTimeBox M η) (hs : |s - s'| ≤ δ) (ht : |t - t'| ≤ δ)
    (hi : |(i : ℝ) - i'| ≤ δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ))
    (hj : |(j : ℝ) - j'| ≤ δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ)) :
    rescaledReward X c n s t i j - rescaledReward X c n s' t' i' j' ≤
      root δ * replaceCost F b₁ b₂ C₂ (C₁ * budget M K u δ ^ k₁) (budget M K u δ) k₂ := by
  have hn := r.hn
  have hM := r.hM
  have hδ := r.hδ
  have hle : δ ≤ η := by linarith [r.hδη]
  have hL := one_le_budget r.hM r.hK r.hu hδ
  have hC := r.hC₁
  have hb := r.hb₂
  obtain ⟨p, hp, -, hr⟩ := r.optimal le_rfl hle h
  obtain ⟨p', hp', -, -⟩ := r.optimal le_rfl hle h'
  obtain ⟨a1, a2, a3, a4, a5⟩ := mem_box hn h
  obtain ⟨b1, b2, b3, b4, b5⟩ := mem_box hn h'
  set L := budget M K u δ with hLd
  set Λ := C₁ * L ^ k₁ with hΛd
  have hΛ : 0 ≤ Λ := by positivity
  set a := n * δ with had
  have a0 : 0 < a := mul_pos hn hδ
  have ra := root_pos a0
  have hsq : δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) = root a ^ 2 := by
    rw [root_sq hδ.le, root_sq hn.le, had, root_mul hn.le hδ.le]; ring
  rw [hsq] at hi hj
  have hB2 : S.B (2 * a) ≤ 2 * b₂ * root a := by
    have h1 : root (2 * a) ≤ 2 * root a := by
      rw [← root_eight a0.le]; exact root_mono (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b₂ by linarith)
    linarith [(r.scale (2 * a) (by linarith)).2]
  have hB0 := (r.scale_pos (2 * a) (by positivity)).le
  have hW2 : S.W (2 * a) ≤ 4 * b₂ ^ 2 * root a ^ 2 := by
    have := pow_le_pow_left₀ hB0 hB2 2
    rw [Scales.W, width]
    linarith
  have hT : n * η ≤ 2 * (n * M) := by
    have := mul_le_mul_of_nonneg_left (show η ≤ 2 * M by linarith [r.hη]) hn.le
    linarith
  have haT : a ≤ 2 * (n * M) := (mul_le_mul_of_nonneg_left hle hn.le).trans hT
  have hsq0 : 0 ≤ M * root n ^ 2 := by positivity
  have J := joins_of (hi := n * M) (T := 2 * (n * M)) (a := a) (L := L) (K := K)
    (Z := 4 * b₂ ^ 2 * Λ + 1) (R := M * root n ^ 2) (r := Λ * S.W (2 * a) + root a ^ 2)
    r.costs r.scale_pos r.hu r.hFC r.hC₂ r.hb₁ r.scale r.poly r.one_le r.t₀_le
    (r.t₀_le.trans haT) (by positivity)
    (by rw [show 2 * (n * M) / a = 2 * M / δ by rw [had]; field_simp]; exact le_rfl)
    (by have := r.width_ge hT; linarith) r.size₂ (by positivity)
    (by have := mul_le_mul_of_nonneg_left hW2 hΛ; linarith) r.cone r.hq
  have tr {x y : ℝ} (h : |x - y| ≤ δ) : |n * x - n * y| ≤ a := by
    rw [← mul_sub, abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left h hn.le
  rw [abs_le] at b1 b2
  obtain ⟨q, hq, hqc⟩ := replace_ends r.cutting a0 J hp hr
    (by
      have := mul_le_mul_of_nonneg_left (r.hδη.trans a3) hn.le
      linarith) (tr hs) (tr ht)
    (by have := mul_le_mul_of_nonneg_left b1.1 hn.le; linarith)
    (mul_le_mul_of_nonneg_left b2.2 hn.le) hi hj b4 b5
  have hle' := (hp'.2 q hq).trans hqc
  rw [hp.rescaled, hp'.rescaled, ← sub_div]
  change _ / root n ≤ _
  rw [div_le_iff₀ (root_pos hn)]
  have e : root a = root δ * root n := by rw [had, mul_comm, root_mul hδ.le hn.le]
  have hB3 := mul_le_mul_of_nonneg_left hB2 hΛ
  calc -p.cost c - -p'.cost c ≤ 2 * (Λ * (2 * b₂ * root a)) + 2 * (root a *
        (9 / 8 * F.C * (2 * b₂) * (1 + (4 * b₂ ^ 2 * Λ + 1) / b₁ ^ 2) ^ F.m +
          C₂ * (2 * b₂) * L ^ k₂)) := by linarith
    _ = _ := by rw [e, replaceCost]; ring

lemma modulus (r : Ready X S F c n M η δ u K C₁ C₂ b₁ b₂ k₁ m₁ k₂) :
    BoxModulus X c n M η δ
      (root δ * replaceCost F b₁ b₂ C₂ (C₁ * budget M K u δ ^ k₁) (budget M K u δ) k₂) := by
  intro s t s' t' i j i' j' h h' hs ht hi hj
  refine abs_sub_le_iff.2 ⟨r.one_side h h' hs ht hi hj, r.one_side h' h ?_ ?_ ?_ ?_⟩ <;>
    rwa [abs_sub_comm]

end Ready

/-- The constant is at most a power of the budget. -/
lemma replaceCost_le {F : Shape} {b₁ b₂ C₁ C₂ : ℝ} {k₁ k₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 1 ≤ b₂)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hF : 1 ≤ F.C) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ L : ℝ, 1 ≤ L →
      replaceCost F b₁ b₂ C₂ (C₁ * L ^ k₁) L k₂ ≤ E * L ^ (k₁ + k₁ * F.m + k₂) := by
  refine ⟨4 * b₂ * C₁ + 2 * (9 / 8 * F.C * (2 * b₂) *
    (1 + (4 * b₂ ^ 2 * C₁ + 1) / b₁ ^ 2) ^ F.m + C₂ * (2 * b₂)), by positivity, fun L hL => ?_⟩
  set e := k₁ + k₁ * F.m + k₂
  have l0 : 0 ≤ L := by linarith
  have p1 : L ^ k₁ ≤ L ^ e := pow_le_pow_right₀ hL (by omega)
  have p2 : L ^ (k₁ * F.m) ≤ L ^ e := pow_le_pow_right₀ hL (by omega)
  have p3 : L ^ k₂ ≤ L ^ e := pow_le_pow_right₀ hL (by omega)
  have one : 1 ≤ L ^ k₁ := one_le_pow₀ hL
  have q : 1 + (4 * b₂ ^ 2 * (C₁ * L ^ k₁) + 1) / b₁ ^ 2 ≤
      (1 + (4 * b₂ ^ 2 * C₁ + 1) / b₁ ^ 2) * L ^ k₁ := by
    have : (4 * b₂ ^ 2 * (C₁ * L ^ k₁) + 1) / b₁ ^ 2 ≤
        (4 * b₂ ^ 2 * C₁ + 1) * L ^ k₁ / b₁ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ L ^ k₁ + (4 * b₂ ^ 2 * C₁ + 1) * L ^ k₁ / b₁ ^ 2 := add_le_add one this
      _ = _ := by ring
  have q' : (1 + (4 * b₂ ^ 2 * (C₁ * L ^ k₁) + 1) / b₁ ^ 2) ^ F.m ≤
      (1 + (4 * b₂ ^ 2 * C₁ + 1) / b₁ ^ 2) ^ F.m * L ^ e := by
    refine (pow_le_pow_left₀ (by positivity) q F.m).trans ?_
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left p2 (by positivity)
  have r1 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ 4 * b₂ * C₁ by positivity)
  have r2 := mul_le_mul_of_nonneg_left q' (show 0 ≤ 9 / 8 * F.C * (2 * b₂) by positivity)
  have r3 := mul_le_mul_of_nonneg_left p3 (show 0 ≤ C₂ * (2 * b₂) by positivity)
  unfold replaceCost
  calc _ = 4 * b₂ * C₁ * L ^ k₁ + 2 * (9 / 8 * F.C * (2 * b₂) *
        (1 + (4 * b₂ ^ 2 * (C₁ * L ^ k₁) + 1) / b₁ ^ 2) ^ F.m + C₂ * (2 * b₂) * L ^ k₂) := by ring
    _ ≤ 4 * b₂ * C₁ * L ^ e + 2 * (9 / 8 * F.C * (2 * b₂) *
        ((1 + (4 * b₂ ^ 2 * C₁ + 1) / b₁ ^ 2) ^ F.m * L ^ e) + C₂ * (2 * b₂) * L ^ e) :=
        add_le_add r1 (mul_le_mul_of_nonneg_left (add_le_add r2 r3) (by norm_num))
    _ = _ := by ring

/-- Step 2 for L:goe-compact. -/
theorem boxControl : BoxControlSupply.{u} := by
  intro α hα v Ω _ P _ N B hm hin M η hM hη hη1
  obtain ⟨S, ph, ⟨B₀, -, hcosts⟩, hint, hcube⟩ := hin
  obtain ⟨b₁, b₂, t₁, hb₁, hb₂, hscale⟩ := scale_root ph.pos hcube
  have rη := root_pos hη
  set K := max 1 (2 * M / (b₁ ^ 2 * root η ^ 2)) with hKd
  have hK : 1 ≤ K := le_max_left _ _
  have hKb : 2 * M ≤ K * (b₁ ^ 2 * root η ^ 2) :=
    (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
  obtain ⟨F, C₂, k₂, hF, hC₂, -, hcost⟩ := hcosts (1 / 8) ⟨by norm_num, by norm_num⟩
  obtain ⟨C₁, k₁, m₁, hC₁, -, -, hord⟩ := hint K hK
  obtain ⟨t₂, hpoly⟩ := eventually_atTop.1 hF.polynomial
  obtain ⟨E, hE, hEL⟩ := replaceCost_le (k₁ := k₁) (k₂ := k₂) hb₁ hb₂ hC₁ hC₂ hF.C_ge
  set e := k₁ + k₁ * F.m + k₂ with he
  -- the two budgets
  have g1 := Real.log_nonneg (show 1 ≤ 2 * M by linarith)
  have g2 := Real.log_nonneg (show 1 ≤ 2 + K by linarith)
  have g3 := Real.log_nonneg (show 1 ≤ 2 + 2 * M / η by
    have : 0 ≤ 2 * M / η := by positivity
    linarith)
  set c₃ := 1 + Real.log (2 * M) + Real.log (2 + K) with hc₃
  set c₅ := 1 + Real.log (2 + 2 * M / η) + Real.log (2 + K) with hc₅
  have hr2M : 0 ≤ root (2 * M) := root_nonneg (by linarith)
  set D := C₁ * c₅ ^ k₁ * (b₂ * root (2 * M)) with hD
  have D0 : 0 ≤ D := by positivity
  have G0 : 0 ≤ E * c₃ ^ e := by positivity
  refine ⟨C₁ + C₂ + D + E * c₃ ^ e, e, by linarith, fun u hu δ hδ hδη => ?_⟩
  set L := budget M K u δ with hL
  have hlin : Tendsto (fun n : ℝ => n * δ) atTop atTop := tendsto_id.atTop_mul_const hδ
  have big (x : ℝ) : ∀ᶠ n : ℝ in atTop, x ≤ n * δ := hlin.eventually_ge_atTop x
  set Z := 4 * b₂ ^ 2 * (C₁ * L ^ k₁) + 1 with hZ
  have hL1 : 1 ≤ L := one_le_budget hM hK hu hδ
  have Z0 : 0 ≤ Z := by positivity
  filter_upwards [eventually_gt_atTop 0, big 1, big S.t₀, big t₁, big t₂, big (C₁ * L ^ m₁),
    big (C₂ * L ^ k₂), big ((Z / F.q) ^ 3)] with n n0 n1 n2 n3 n4 n5 n6 n7
  have hT : S.t₀ ≤ 2 * (n * M) := by
    have := mul_le_mul_of_nonneg_left (show δ ≤ 2 * M by linarith) n0.le
    linarith
  have cone : Z * root (n * δ) ^ 2 ≤ F.q * (n * δ) := by
    have a0 : 0 ≤ n * δ := by positivity
    have h1 : Z / F.q ≤ root (n * δ) := by
      rw [← cube_root (div_nonneg Z0 hF.q_pos.le)]
      exact root_mono (by have := hF.q_pos; positivity) n7
    rw [div_le_iff₀ hF.q_pos] at h1
    calc Z * root (n * δ) ^ 2 ≤ root (n * δ) * F.q * root (n * δ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = F.q * root (n * δ) ^ 3 := by ring
      _ = _ := by rw [root_cube a0]
  -- the bounds on one good realization
  have good (X : AxisZ) (hX : Cutting X)
      (h1 : Controlled S (v 0) K C₁ k₁ m₁ (-(n * M)) (2 * (n * M)) 0 u X)
      (h2 : Interior.CostComparison S (v 0) F (1 / 8) C₂ k₂ (-(n * M)) (2 * (n * M))
        ((0 : ℤ) : ℝ) u X) :
      BoxBounded X (v 0) n M η ((C₁ + C₂ + D + E * c₃ ^ e) * (1 + u) ^ e) ∧
        BoxModulus X (v 0) n M η δ ((C₁ + C₂ + D + E * c₃ ^ e) * δ ^ (1 / 3 : ℝ) *
          (u + Real.log (2 + 1 / δ)) ^ e) := by
    have r : Ready X S F (v 0) n M η δ u K C₁ C₂ b₁ b₂ k₁ m₁ k₂ :=
      { cutting := hX, intervals := h1, costs := h2, scale_pos := ph.pos, hn := n0, hM := hM
        hu := hu, hK := hK, hC₁ := hC₁, hC₂ := hC₂, hFC := hF.C_ge, hq := hF.q_pos.le
        hb₁ := hb₁, hb₂ := hb₂, hδ := hδ, hδη := by linarith, hη := hη1, hKb := hKb
        one_le := n1, t₀_le := n2, scale := fun t ht => hscale t (n3.trans ht)
        poly := fun t ht => hpoly t (n4.trans ht), size₁ := n5, size₂ := n6, cone := cone }
    constructor
    · intro s t i j h
      obtain ⟨h3, h4⟩ := r.bounded s t i j h
      refine ⟨h3, h4.trans ?_⟩
      have b0 := one_le_budget hM hK hu hη
      have b1 : budget M K u η ≤ c₅ * (1 + u) := by
        have := mul_nonneg (add_nonneg g3 g2) (show 0 ≤ u by linarith)
        rw [budget, hc₅]; linarith
      calc C₁ * budget M K u η ^ k₁ * (b₂ * root (2 * M))
          ≤ C₁ * (c₅ * (1 + u)) ^ k₁ * (b₂ * root (2 * M)) := by gcongr
        _ = D * (1 + u) ^ k₁ := by rw [mul_pow, hD]; ring
        _ ≤ D * (1 + u) ^ e := by
            gcongr
            · linarith
            · omega
        _ ≤ _ := by gcongr; linarith
    · intro s t s' t' i j i' j' h h' h3 h4 h5 h6
      refine (r.modulus s t s' t' i j i' j' h h' h3 h4 h5 h6).trans ?_
      have g4 := Real.log_nonneg (show 1 ≤ 2 + 1 / δ by
        have : 0 ≤ 1 / δ := by positivity
        linarith)
      set Y := u + Real.log (2 + 1 / δ) with hY
      have b1 : L ≤ c₃ * Y := by
        have h7 : Real.log (2 + 2 * M / δ) ≤ Real.log (2 * M) + Real.log (2 + 1 / δ) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          refine Real.log_le_log (by positivity) ?_
          rw [show 2 * M * (2 + 1 / δ) = 4 * M + 2 * M / δ by ring]
          linarith
        have := mul_nonneg (add_nonneg g1 g2) (show 0 ≤ Y - 1 by linarith)
        rw [hL, budget, hc₃]
        linarith
      have rδ := root_nonneg hδ.le
      calc root δ * replaceCost F b₁ b₂ C₂ (C₁ * L ^ k₁) L k₂ ≤ root δ * (E * L ^ e) :=
            mul_le_mul_of_nonneg_left (hEL L hL1) rδ
        _ ≤ root δ * (E * (c₃ * Y) ^ e) := by gcongr
        _ = E * c₃ ^ e * root δ * Y ^ e := by rw [mul_pow]; ring
        _ ≤ (C₁ + C₂ + D + E * c₃ ^ e) * root δ * Y ^ e := by gcongr; linarith
  -- the exceptional event
  have p1 := hord (-(n * M)) (2 * (n * M)) 0 u hT hu
  have p2 := hcost (2 * (n * M)) hT (-(n * M)) 0 u hu
  have ae : ∀ᵐ ω ∂P.prod P, Cutting (wholeAxis N B ω) := by
    filter_upwards [lineInput.2.2 α hα Ω P N B hm] with ω h
    exact (lineInput.{0}.2.1 _ h.1).1
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add p1 p2).trans ?_))
  · filter_upwards [ae] with ω hω hbad
    by_contra hn
    have hn := not_or.1 hn
    exact hbad (good _ hω (not_not.1 hn.1) (not_not.1 hn.2))
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end TetrominoDeposition.Goe
