/-
Le Chen. L:mix-a44 on one sample. The event of E:mix-53 gives the two bounds of the descent,
and a near-best path starts it in three steps: first its cost and its other end, then all its
sites, then its parts. All radii and errors are functions of one size H, with powers that do
not depend on the sample. The maxima exist because the lower bound for the cost bounds the
number of launches. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Ordinary.Shape
import TetrominoDeposition.Shells.Intervals.Errors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Ordinary

open Graphical (Time)
open Ages (Diagram)
open Shells.Intervals (log_mul log_nonneg log_power)

universe v

/-- The error of E:mix-53 on a piece of length h, against the scale of any longer age l. -/
def Paid (A A' : ℝ → ℝ) (t₀ t₁ C E : ℝ) (p : ℕ) : Prop :=
  ∀ h l : ℝ, t₁ ≤ l → 0 < h → h ≤ l →
    C * A' (max h t₀) * (1 + Real.log (2 + l / max 1 h)) ^ p ≤ E * A l

theorem paid_supply (hr : UniformPowerRatio.{v}) {t₀ C : ℝ} (ht₀ : 1 ≤ t₀) (hC : 1 ≤ C) (p : ℕ) :
    ∃ E r₀ : ℝ, 1 ≤ E ∧ t₀ ≤ r₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S)
      (A' : ℝ → ℝ), ScaleFrom X t₀ A' → Paid A' A' t₀ r₀ C E p := by
  obtain ⟨a, _, R, r₁, ha, -, -, hR, -, hr⟩ := hr
  let t := max t₀ r₁
  have ht : 1 ≤ t := ht₀.trans (le_max_left _ _)
  obtain ⟨E, hE, hp⟩ := log_power ha (show 0 ≤ t by linarith) p
  refine ⟨C * (E * R), t, one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le hE hR),
    le_max_left _ _, fun S _ X A hA h l hl hh hhl => ?_⟩
  let k := max t h
  have hk0 : t₀ ≤ k := (le_max_left t₀ r₁).trans (le_max_left _ _)
  have hk : 0 < k := by linarith
  have hkl : k ≤ l := max_le hl hhl
  have h1 : 0 < max 1 h := lt_max_of_lt_left one_pos
  have hx : 1 ≤ l / k := (one_le_div hk).2 hkl
  have hkt : k ≤ t * max 1 h := max_le (le_mul_of_one_le_right (by linarith) (le_max_left _ _))
    ((le_max_right _ _).trans (le_mul_of_one_le_left h1.le ht))
  have h2 : l / max 1 h ≤ t * (l / k) := by
    rw [← mul_div_assoc, div_le_div_iff₀ h1 hk]
    nlinarith [hk.le.trans hkl]
  have h3 : 0 ≤ l / max 1 h := div_nonneg (hk.le.trans hkl) h1.le
  have h4 : (1 + Real.log (2 + l / max 1 h)) ^ p ≤ E * (l / k) ^ a :=
    (pow_le_pow_left₀ (by linarith [log_nonneg h3])
      (add_le_add le_rfl (Real.log_le_log (by linarith) (by linarith))) p).trans (hp _ hx)
  have hAk := hA k hk0
  have hAl := hA l (hk0.trans hkl)
  have h5 : A (max h t₀) ≤ A k := scale_grows (by linarith [le_max_right h t₀])
    (max_le (le_max_right _ _) hk0) (hA _ (le_max_right _ _)) hAk
  have h6 := (hr S X k l _ _ ((le_max_right t₀ r₁).trans (le_max_left _ _)) hkl hAk hAl).1
  rw [div_le_div_iff₀ (by linarith) (by linarith [hAk.1])] at h6
  have h7 := hAk.1
  have h8 : 0 ≤ (1 + Real.log (2 + l / max 1 h)) ^ p :=
    pow_nonneg (by linarith [log_nonneg h3]) p
  calc _ ≤ C * A k * (E * (l / k) ^ a) := by gcongr
    _ = C * (E * ((l / k) ^ a * A k)) := by ring
    _ ≤ C * (E * (A l * R)) := by gcongr
    _ = _ := by ring

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S} {A A' : ℝ → ℝ}
  {t₀ t₁ C E ε qs lam b T u z D s H N : ℝ} {p : ℕ}

/-- The budget of a piece, up to one logarithm of its length. -/
lemma budget_le {l h : ℝ} {i j : ℤ} (hu : 1 ≤ u) (hT : t₀ ≤ T) (hs : 0 < s) (hsl : s ≤ l)
    (hlT : l ≤ T) (hD : 0 ≤ D) (hN : 0 ≤ N) (hA : 0 < A' T)
    (hH : u + Real.log (2 + T / s) + Real.log (2 + D) ≤ H)
    (near : min |(i:ℝ) - z| |(j:ℝ) - z| ≤ (D + N) * A' T ^ 2) :
    0 ≤ costBudget A' t₀ T u z h i j ∧
      costBudget A' t₀ T u z h i j ≤ (H + N) * (1 + Real.log (2 + l / max 1 h)) := by
  have hl0 : 0 < l := by linarith
  have hT0 : 0 < T := by linarith
  have h1 : 0 < max 1 h := lt_max_of_lt_left one_pos
  have hW : 0 < A' T ^ 2 := by positivity
  have a1 : 0 ≤ T / max 1 h := by positivity
  have a2 : 0 ≤ min |(i:ℝ) - z| |(j:ℝ) - z| / A' T ^ 2 :=
    div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hW.le
  have a3 : 0 ≤ l / max 1 h := by positivity
  have a4 : 0 ≤ T / s := by positivity
  have e1 : Real.log (2 + T / max 1 h) ≤ Real.log (2 + T / s) + Real.log (2 + l / max 1 h) := by
    refine (Real.log_le_log (by linarith) ?_).trans (log_mul a4 a3)
    have : T / max 1 h ≤ T / s * (l / max 1 h) := by
      rw [div_mul_div_comm, div_le_div_iff₀ h1 (by positivity)]
      nlinarith [mul_pos hT0 h1]
    linarith
  have e2 : Real.log (2 + min |(i:ℝ) - z| |(j:ℝ) - z| / A' T ^ 2) ≤ Real.log (2 + D) + N := by
    have k1 := (div_le_iff₀ hW).2 near
    calc _ ≤ Real.log ((2 + D) * (1 + N)) :=
          Real.log_le_log (by linarith) (by nlinarith [mul_nonneg hD hN])
      _ = Real.log (2 + D) + Real.log (1 + N) := Real.log_mul (by linarith) (by linarith)
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + N by linarith)]
  have k1 := log_nonneg a1
  have k2 := log_nonneg a2
  have k3 := log_nonneg a3
  have k4 := log_nonneg a4
  have k5 := log_nonneg hD
  unfold costBudget
  rw [max_eq_left hT]
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ H + N - 1 by linarith) k3]

/-- The data of one sample: the event of E:mix-53 and the sizes on it. -/
structure Sample (X : Diagram S) (ω : S) (A A' : ℝ → ℝ) (t₀ t₁ Cc C E ε qs lam b T u z D s H : ℝ)
    (p : ℕ) : Prop where
  hold : ω ∈ costsHold X A' t₀ qs lam ε Cc p b T u z
  paid : Paid A A' t₀ t₁ Cc E p
  agree : ∀ l, t₁ ≤ l → A' l = A l
  one : ∀ l, t₁ ≤ l → 1 ≤ A l
  t₀_ge : 1 ≤ t₀
  t₁_ge : t₀ ≤ t₁
  Cc_ge : 1 ≤ Cc
  C_ge : 1 ≤ C
  E_ge : 1 ≤ E
  eps : 0 < ε
  eps_le : ε ≤ 1/2
  u_ge : 1 ≤ u
  D_ge : 1 ≤ D
  base : t₁ ≤ s
  T_ge : s ≤ T
  one' : ∀ l, t₀ ≤ l → 1 ≤ A' l
  size : u + Real.log (2 + T / s) + Real.log (2 + D) ≤ H
  slope : lam ≤ C
  nonneg : ∀ h x, 0 ≤ h → 0 ≤ costShape X lam h x
  zero : ∀ x, costShape X lam 0 x = lam * |x|
  cut : ∀ h x, 0 < h → h * cutDual X qs lam (x / h) = costShape X lam h x
  dual : ∀ h x, 0 < h → |x| ≤ qs * h →
    h * Shells.Dual.phi X.speed (x / h) = costShape X lam h x

/-- The error of the two bounds, for ends within (D + N) A(T)² of z. -/
def err (E C : ℝ) (p : ℕ) (H N : ℝ) : ℝ := E * (H + N) ^ p + C + 1

namespace Sample
variable {Cc : ℝ} (g : Sample X ω A A' t₀ t₁ Cc C E ε qs lam b T u z D s H p)
include g

lemma s_pos : 1 ≤ s := by linarith [g.t₀_ge, g.t₁_ge, g.base]

lemma H_ge : 1 ≤ H := by
  have h1 := g.u_ge
  have h2 := g.size
  have h3 := g.s_pos
  have h4 := g.D_ge
  have := log_nonneg (show 0 ≤ T / s from div_nonneg (by linarith [g.T_ge]) (by linarith))
  have := log_nonneg (show 0 ≤ D by linarith)
  linarith

lemma err_ge (hN : 0 ≤ N) : 1 ≤ err E C p H N := by
  have h1 := g.H_ge
  have h2 := g.E_ge
  have h3 := g.C_ge
  have : 0 ≤ E * (H + N) ^ p := by positivity
  unfold err
  linarith

/-- The error of E:mix-53 on a piece of length h ≤ l. -/
lemma pays {l h : ℝ} {i j : ℤ} (hh : 0 < h) (hhl : h ≤ l) (hsl : s ≤ l) (hlT : l ≤ T)
    (hN : 0 ≤ N) (near : min |(i:ℝ) - z| |(j:ℝ) - z| ≤ (D + N) * A T ^ 2) :
    Cc * A' (max h t₀) * costBudget A' t₀ T u z h i j ^ p ≤ E * (H + N) ^ p * A l := by
  have hs := g.s_pos
  have hT := g.base.trans g.T_ge
  have e := g.agree T hT
  have hAT := g.one T hT
  obtain ⟨h0, h1⟩ := budget_le (A' := A') (h := h) (i := i) (j := j) (z := z) (N := N) g.u_ge
    (g.t₁_ge.trans hT) (show 0 < s by linarith) hsl hlT (show 0 ≤ D by linarith [g.D_ge]) hN
    (by rw [e]; linarith) g.size (by rw [e]; exact near)
  have hH := g.H_ge
  have hA' : 0 ≤ Cc * A' (max h t₀) :=
    mul_nonneg (by linarith [g.Cc_ge]) (by linarith [g.one' _ (le_max_right h t₀)])
  have h3 : 0 ≤ Real.log (2 + l / max 1 h) :=
    log_nonneg (div_nonneg (by linarith) (lt_max_of_lt_left one_pos).le)
  calc _ ≤ Cc * A' (max h t₀) * ((H + N) * (1 + Real.log (2 + l / max 1 h))) ^ p := by gcongr
    _ = (H + N) ^ p * (Cc * A' (max h t₀) * (1 + Real.log (2 + l / max 1 h)) ^ p) := by
      rw [mul_pow]; ring
    _ ≤ (H + N) ^ p * (E * A l) :=
      mul_le_mul_of_nonneg_left (g.paid h l (g.base.trans hsl) hh hhl) (by positivity)
    _ = _ := by ring

variable {r f : ℝ}

theorem low (hr : b ≤ r) (hf : f ≤ b + T) (hN : 0 ≤ N) :
    Low X ω A (costShape X lam) ε (err E C p H N) s r f z ((D + N) * A T ^ 2) := by
  intro c d l m i j q V hrc hcd hdf hm k near hsl hdl hlf
  have hA := g.one l (g.base.trans hsl)
  have hP : 0 ≤ E * (H + N) ^ p := by have := g.H_ge; have := g.E_ge; positivity
  have hC := g.C_ge
  have hl' := g.slope
  rcases hcd.eq_or_lt with rfl | hlt
  · obtain ⟨h1, h2, -⟩ := piece_instant hm k
    have h3 := g.nonneg 0 ((i:ℝ) - j) le_rfl
    have h4 : costShape X lam 0 ((i:ℝ) - j) ≤ C := by
      rw [g.zero]
      calc lam * |(i:ℝ) - j| ≤ C * |(i:ℝ) - j| := mul_le_mul_of_nonneg_right hl' (abs_nonneg _)
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = C := mul_one C
    rw [sub_self]
    have h5 := mul_nonneg g.eps.le h3
    have h6 : C + 1 ≤ err E C p H N * A l := by
      have : C + 1 ≤ err E C p H N := by unfold err; linarith
      nlinarith
    linarith
  · have h1 := (g.hold c d i j (hr.trans hrc) hlt (hdf.trans hf)).1 m hm q V k
    have h2 := g.pays (sub_pos.2 hlt) hdl hsl (by linarith) hN near
    rw [g.cut _ _ (sub_pos.2 hlt)] at h1
    refine le_trans ?_ h1
    have h3 : 0 ≤ (C + 1) * A l := by positivity
    unfold err
    linarith

theorem up (hr : b ≤ r) (hf : f ≤ b + T) (hN : 0 ≤ N) (hs : err E C p H N ≤ s) :
    Up X ω A (costShape X lam) qs ε (err E C p H N) s r f z ((D + N) * A T ^ 2) := by
  intro c d m i j hrc hsd hdf hm near hij
  have hs1 := g.s_pos
  have hl0 : 0 < d - c := by linarith
  have hA := g.one (d - c) (g.base.trans hsd)
  have hC := g.C_ge
  have h2 := g.pays hl0 le_rfl hsd (by linarith) hN near
  have e : A' (max (d - c) t₀) = A (d - c) := by
    rw [max_eq_left (g.t₁_ge.trans (g.base.trans hsd)), g.agree _ (g.base.trans hsd)]
  have h3 : Cc * costBudget A' t₀ T u z (d - c) i j ^ p ≤ d - c := by
    rw [e] at h2
    have h4 : Cc * costBudget A' t₀ T u z (d - c) i j ^ p ≤ E * (H + N) ^ p := by
      refine le_of_mul_le_mul_right ?_ (show 0 < A (d - c) by linarith)
      linarith
    unfold err at hs
    linarith
  obtain ⟨q, V, k, h4⟩ := (g.hold c d i j (hr.trans hrc) (sub_pos.1 hl0) (hdf.trans hf)).2 hij h3 m
    hm.1 hm.2
  refine ⟨q, V, k, ?_⟩
  change pathCost X (d - c) q ≤ _ at h4
  rw [g.dual _ _ hl0 hij] at h4
  refine h4.trans ?_
  have h5 : 0 ≤ (C + 1) * A (d - c) := by positivity
  unfold err
  linarith

end Sample

/-- The first part of a path, when the whole cost is bounded and one of its ends is near. -/
lemma split_near {Φ : ℝ → ℝ → ℝ} {B₀ Q J : ℝ} {n : ℕ} (F : Frame A Φ B₀ C Q J t₁ n)
    {e r f c d v M G : ℝ} (hε' : ε ≤ 1/2) (hst : t₁ ≤ s)
    (low : Low X ω A Φ ε e s r f z M) (hrc : r ≤ c) (hdf : d ≤ f) (hs : s ≤ d - c)
    (hcv : c ≤ v) (hvd : v ≤ d) {m₁ m₂ : Set Time} {i o j q₁ q₂ : ℤ} {V₁ V₂ : Set ℤ}
    (b₁ : Between X v d m₁) (b₂ : Between X c v m₂) (k₁ : pieceOn X v m₁ i o q₁ V₁ ω)
    (k₂ : pieceOn X c m₂ o j q₂ V₂ ω) (n₁ : |(i:ℝ) - z| ≤ M) (n₂ : |(j:ℝ) - z| ≤ M)
    (hG : 0 ≤ G + 2 * e) (cost : pathCost X (d - c) (q₁ + q₂) ≤ G * A (d - c)) :
    |(i:ℝ) - o| ≤ (1 + C * (2 * (G + 2 * e))) * A (d - c) ^ 2 := by
  have hs0 : 0 < s := by linarith [F.t₁_ge]
  have l1 := low v d (d - c) m₁ i o q₁ V₁ (hrc.trans hcv) hvd hdf b₁ k₁
    ((min_le_left _ _).trans n₁) hs (by linarith) (by linarith)
  have l2 := low c v (d - c) m₂ o j q₂ V₂ hrc hcv (hvd.trans hdf) b₂ k₂
    ((min_le_right _ _).trans n₂) hs (by linarith) (by linarith)
  have c1 : pathCost X (d - c) (q₁ + q₂) = pathCost X (d - v) q₁ + pathCost X (v - c) q₂ := by
    rw [← cost_add, show d - v + (v - c) = d - c by ring]
  have h4 := F.anti (d - v) (d - c) ((i:ℝ) - o) (by linarith) (by linarith)
  have h5 := F.nonneg (v - c) ((o:ℝ) - j) (by linarith)
  have h6 := F.nonneg (d - c) ((i:ℝ) - o) (by linarith)
  have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - ε by linarith)
  have h8 := mul_nonneg (show 0 ≤ 1 - ε by linarith) h5
  have h9 := mul_le_mul_of_nonneg_right hε' h6
  refine F.solve (hst.trans hs) (by linarith) ?_
  linarith

section Sizes

variable (B₀ C J E : ℝ) (p n : ℕ) (H : ℝ)

/-- The cost of the whole path, in units of its scale. -/
def cost₀ : ℝ := 2 * C * (1 + H) ^ n + err E C p H 0 + H
/-- The distance of its two ends. -/
def far₁ : ℝ := 1 + C * (2 * (cost₀ C E p n H + 2 * err E C p H 0))
/-- The distance of its sites from the first one. -/
def far₂ : ℝ := 1 + C * (2 * (cost₀ C E p n H + 2 * err E C p H (far₁ C E p n H)))
/-- The error of the bounds for its parts. -/
def err₂ : ℝ := err E C p H (far₁ C E p n H + far₂ C E p n H) + H
/-- The displacements of its parts in the steps of the descent. -/
def step₂ : ℝ := 21 * C * J * err₂ C E p n H + 2 * far₂ C E p n H
/-- The bound of E:mix-55. -/
def last₂ : ℝ :=
  2 * (1 + C * (2 * (2 * C * (1 + B₀ * step₂ C J E p n H) ^ n + 4 * err₂ C E p n H)))
/-- The factor of the size test. -/
def test₂ : ℝ := B₀ * (B₀ * step₂ C J E p n H + H + 1) + err E C p H 0

end Sizes

/-- **L:mix-a44 on one sample.** -/
theorem ordinary_on {Cc c B₀ J ρ K : ℝ} {n M : ℕ}
    (g : Sample X ω A A' t₀ t₁ Cc C E ε (A ρ ^ 2 / ρ) lam b T u z D s H p)
    (sh : Shaped X A lam ρ B₀ C J t₁ c n M) (small : 20 * J * ε ≤ 1) (hK : 1 ≤ K) (hKH : K ≤ H)
    (test : c * test₂ B₀ C J E p n H ^ M ≤ s) {r f : ℝ} (hr : b ≤ r) (hr0 : 0 ≤ r)
    (hf : f ≤ b + T) (hl : s ≤ f - r) {w : Set Time} (hw : Between X r f w) :
    BestExists X r w z (D * A T ^ 2) (K * A (f - r) ^ 2) ω ∧
      ∀ (x y q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω →
        NearBest X r w z (D * A T ^ 2) (K * A (f - r) ^ 2) (K * A s) x y q ω →
          PiecesBounded X A r s (last₂ B₀ C J E p n H) w x y q ω := by
  have F := sh.frame
  have hC := g.C_ge
  have hB := F.B₀_ge
  have hJ := F.J_ge
  have hH := g.H_ge
  have hs1 := g.s_pos
  have hlT : f - r ≤ T := by linarith
  -- the sizes
  set e₀ := err E C p H 0 with he₀
  set G := cost₀ C E p n H with hG
  set N₁ := far₁ C E p n H with hN₁
  set e₁ := err E C p H N₁ with he₁
  set N₂ := far₂ C E p n H with hN₂
  set e₂ := err₂ C E p n H with he₂
  set Y := step₂ C J E p n H with hY
  set P := test₂ B₀ C J E p n H with hP
  have d1 : G = 2 * C * (1 + H) ^ n + e₀ + H := rfl
  have d2 : N₁ = 1 + C * (2 * (G + 2 * e₀)) := rfl
  have d3 : N₂ = 1 + C * (2 * (G + 2 * e₁)) := rfl
  have d4 : e₂ = err E C p H (N₁ + N₂) + H := rfl
  have d5 : Y = 21 * C * J * e₂ + 2 * N₂ := rfl
  have d6 : P = B₀ * (B₀ * Y + H + 1) + e₀ := rfl
  have p0 : 1 ≤ e₀ := g.err_ge le_rfl
  have pG : 0 ≤ G := by rw [d1]; positivity
  have p1 : 1 ≤ N₁ := by
    rw [d2]
    have : 0 ≤ C * (2 * (G + 2 * e₀)) := by positivity
    linarith
  have p2 : 1 ≤ e₁ := g.err_ge (by linarith)
  have p3 : 1 ≤ N₂ := by
    rw [d3]
    have : 0 ≤ C * (2 * (G + 2 * e₁)) := by positivity
    linarith
  have p4 : 1 ≤ err E C p H (N₁ + N₂) := g.err_ge (by linarith)
  have p5 : 1 ≤ e₂ := by linarith
  have p6 : e₂ ≤ Y := by
    have h1 : 1 ≤ 21 * C * J := by nlinarith
    rw [d5]
    nlinarith
  have p7 : Y ≤ B₀ * Y := le_mul_of_one_le_left (by linarith) (by linarith)
  have pin : B₀ * Y + H + 1 ≤ B₀ * (B₀ * Y + H + 1) :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  -- the size test
  have slow : ∀ l, s ≤ l → P * (A l ^ 2 / l) < A ρ ^ 2 / ρ := fun l h =>
    sh.slow l P (by linarith) (g.base.trans h) (test.trans h)
  have hPs : P ≤ s := by
    have h1 := (slow s le_rfl).trans_le sh.speed_le
    have h2 := g.one s g.base
    rw [← mul_div_assoc, div_lt_one (by linarith)] at h1
    have h3 : P ≤ P * A s ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ h2)
    linarith
  have weak : ∀ l k, s ≤ l → 0 ≤ k → k ≤ B₀ * Y + H + 1 → B₀ * (k * A l ^ 2 / l) < A ρ ^ 2 / ρ := by
    intro l k h h0 hk
    refine lt_of_le_of_lt ?_ (slow l h)
    have h3 : 0 ≤ A l ^ 2 / l := div_nonneg (sq_nonneg _) (by linarith)
    calc _ = B₀ * k * (A l ^ 2 / l) := by ring
      _ ≤ P * (A l ^ 2 / l) := by
        refine mul_le_mul_of_nonneg_right ?_ h3
        have := mul_le_mul_of_nonneg_left hk (show 0 ≤ B₀ by linarith)
        linarith
  -- the scales
  have hAs := g.one s g.base
  have hAl := g.one (f - r) (g.base.trans hl)
  have hAT := F.mono (f - r) T (g.base.trans hl) hlT
  have hAT2 : A (f - r) ^ 2 ≤ A T ^ 2 := pow_le_pow_left₀ (by linarith) hAT 2
  have hAsl := F.mono s (f - r) g.base hl
  have hD := g.D_ge
  have hl0 : 0 < f - r := by linarith
  have hrf : r ≤ f := by linarith
  -- the bounds of the first step
  have low₀ := g.low hr hf (N := 0) le_rfl
  have up₀ := g.up hr hf (N := 0) le_rfl (by linarith)
  rw [← he₀, add_zero] at low₀ up₀
  have cone : K * A (f - r) ^ 2 ≤ A ρ ^ 2 / ρ * (f - r) := by
    have h1 := weak (f - r) K hl (by linarith) (by linarith)
    have h2 : 0 ≤ K * A (f - r) ^ 2 / (f - r) := by positivity
    rw [← div_le_iff₀ hl0]
    nlinarith
  have connect : ∀ x y : ℤ, min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * A T ^ 2 →
      |(x:ℝ) - y| ≤ K * A (f - r) ^ 2 → ∃ (q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω ∧
        pathCost X (f - r) q ≤ (2 * C * (1 + H) ^ n + e₀) * A (f - r) := by
    intro x y hn hxy
    obtain ⟨q, V, k, h1⟩ := up₀ r f w x y le_rfl hl le_rfl hw hn (hxy.trans cone)
    refine ⟨q, V, k, h1.trans ?_⟩
    have h2 := F.poly (f - r) ((x:ℝ) - y) (g.base.trans hl) (by
      refine lt_of_le_of_lt ?_ (weak (f - r) K hl (by linarith) (by linarith))
      gcongr)
    have h3 : |(x:ℝ) - y| / A (f - r) ^ 2 ≤ H :=
      ((div_le_iff₀ (by positivity)).2 hxy).trans hKH
    have h4 : costShape X lam (f - r) ((x:ℝ) - y) ≤ C * A (f - r) * (1 + H) ^ n :=
      h2.trans (by gcongr)
    have h5 := F.nonneg (f - r) ((x:ℝ) - y) hl0.le
    have h6 := mul_le_mul_of_nonneg_right g.eps_le h5
    linarith
  have self : ∀ x : ℤ, |(x:ℝ) - x| ≤ K * A (f - r) ^ 2 := fun x => by
    rw [sub_self, abs_zero]; positivity
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have bounded : ∃ N : ℤ, ∀ (x y q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω →
      min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * A T ^ 2 → q ≤ N := by
    refine ⟨⌊((f - r) * X.speed 0 + X.drift * (f - r) + e₀ * A (f - r)) / X.d⌋,
      fun x y q V k hn => ?_⟩
    have h1 := low₀ r f (f - r) w x y q V le_rfl hrf le_rfl hw k hn hl le_rfl le_rfl
    have h2 := mul_nonneg (show 0 ≤ 1 - ε by linarith [g.eps_le])
      (F.nonneg (f - r) ((x:ℝ) - y) hl0.le)
    rw [Int.le_floor, le_div_iff₀ hd]
    unfold pathCost at h1
    linarith
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_, fun x y hn hxy => ?_⟩, fun x y q V k nb => ?_⟩
  · obtain ⟨N, hN⟩ := bounded
    obtain ⟨q₀, V₀, k₀, -⟩ := connect x x ((min_le_left _ _).trans hx) (self x)
    obtain ⟨q, ⟨y, V, k⟩, h⟩ := Int.exists_greatest_of_bdd
      (P := fun q => ∃ (y : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω)
      ⟨N, fun q ⟨y, V, k⟩ => hN x y q V k ((min_le_left _ _).trans hx)⟩ ⟨q₀, x, V₀, k₀⟩
    exact ⟨y, q, V, k, fun y' q' V' k' => h q' ⟨y', V', k'⟩⟩
  · obtain ⟨N, hN⟩ := bounded
    obtain ⟨q₀, V₀, k₀, -⟩ := connect y y ((min_le_left _ _).trans hy) (self y)
    obtain ⟨q, ⟨x, V, k⟩, h⟩ := Int.exists_greatest_of_bdd
      (P := fun q => ∃ (x : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω)
      ⟨N, fun q ⟨x, V, k⟩ => hN x y q V k ((min_le_right _ _).trans hy)⟩ ⟨q₀, y, V₀, k₀⟩
    exact ⟨x, q, V, k, fun x' q' V' k' => h q' ⟨x', V', k'⟩⟩
  · obtain ⟨N, hN⟩ := bounded
    obtain ⟨q₀, V₀, k₀, -⟩ := connect x y hn hxy
    obtain ⟨q, ⟨V, k⟩, h⟩ := Int.exists_greatest_of_bdd
      (P := fun q => ∃ V : Set ℤ, pieceOn X r w x y q V ω)
      ⟨N, fun q ⟨V, k⟩ => hN x y q V k hn⟩ ⟨q₀, V₀, k₀⟩
    exact ⟨q, V, k, fun q' V' k' => h q' ⟨V', k'⟩⟩
  -- the cost of the whole path, and one of its ends
  have hKs : K * A s ≤ H * A (f - r) := by gcongr
  have slack : ∀ q' : ℤ, X.d * q' ≤ X.d * q + K * A s →
      pathCost X (f - r) q' ≤ (2 * C * (1 + H) ^ n + e₀) * A (f - r) →
        pathCost X (f - r) q ≤ G * A (f - r) := by
    intro q' h1 h2
    rw [d1]
    unfold pathCost at h2 ⊢
    linarith
  have start : min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * A T ^ 2 ∧
      pathCost X (f - r) q ≤ G * A (f - r) ∧
        ∀ (q' : ℤ) (V : Set ℤ), pieceOn X r w x y q' V ω → X.d * q' ≤ X.d * q + K * A s := by
    rcases nb with ⟨hx, h⟩ | ⟨hy, h⟩ | ⟨hn, hxy, h⟩
    · obtain ⟨q₀, V₀, k₀, h₀⟩ := connect x x ((min_le_left _ _).trans hx) (self x)
      exact ⟨(min_le_left _ _).trans hx, slack q₀ (h x q₀ V₀ k₀) h₀, fun q' V' k' => h y q' V' k'⟩
    · obtain ⟨q₀, V₀, k₀, h₀⟩ := connect y y ((min_le_left _ _).trans hy) (self y)
      exact ⟨(min_le_right _ _).trans hy, slack q₀ (h y q₀ V₀ k₀) h₀, fun q' V' k' => h x q' V' k'⟩
    · obtain ⟨q₀, V₀, k₀, h₀⟩ := connect x y hn hxy
      exact ⟨hn, slack q₀ (h q₀ V₀ k₀) h₀, h⟩
  obtain ⟨hn, cost, best⟩ := start
  -- the other end
  have ends : |(x:ℝ) - y| ≤ N₁ * A (f - r) ^ 2 := by
    have h1 := low₀ r f (f - r) w x y q V le_rfl hrf le_rfl hw k hn hl le_rfl le_rfl
    have h2 := F.nonneg (f - r) ((x:ℝ) - y) hl0.le
    have h3 := mul_le_mul_of_nonneg_right g.eps_le h2
    have h4 := F.solve (g.base.trans hl) (G := 2 * (G + 2 * e₀)) (x := (x:ℝ) - y) (by positivity)
      (by have : 0 ≤ e₀ * A (f - r) := by positivity
          linarith)
    exact h4
  have wide : N₁ * A (f - r) ^ 2 ≤ N₁ * A T ^ 2 := by gcongr
  have both : |(x:ℝ) - z| ≤ (D + N₁) * A T ^ 2 ∧ |(y:ℝ) - z| ≤ (D + N₁) * A T ^ 2 := by
    have h1 : (0:ℝ) ≤ N₁ * A T ^ 2 := by positivity
    rcases min_le_iff.1 hn with h | h
    · refine ⟨by linarith, ?_⟩
      have := abs_sub_le (y:ℝ) x z
      rw [abs_sub_comm (y:ℝ) x] at this
      linarith
    · refine ⟨?_, by linarith⟩
      have := abs_sub_le (x:ℝ) y z
      linarith
  -- all ends of its parts
  have low₁ := g.low hr hf (N := N₁) (by linarith)
  rw [← he₁] at low₁
  have parts : ∀ a b' m i j p', r ≤ a → s ≤ b' - a → b' ≤ f → Between X a b' m → m ⊆ w →
      Part X ω r w x y q a b' m i j p' →
        |(x:ℝ) - i| ≤ N₂ * A (f - r) ^ 2 ∧ |(x:ℝ) - j| ≤ N₂ * A (f - r) ^ 2 := by
    intro a b' m i j p' hra hs hbf hm hmw hp
    obtain ⟨q₁, q₃, V₁, V₂, V₃, k₁, k₂, k₃, rfl⟩ := hp
    have ha := hr0.trans hra
    have hab : a < b' := by linarith
    obtain ⟨U, k₄⟩ := piece_join (between_head hw hm hab hra hbf) hm
      (between_lower hw hm hab.le hbf) rfl (lower_lt hm) k₂ k₃
    obtain ⟨U', k₅⟩ := piece_join (between_rest hw hm hab hra hbf)
      (between_upper hw hm hra hab.le) hm rfl (lt_upper hm) k₁ k₂
    have hG0 : 0 ≤ G + 2 * e₁ := by linarith
    exact ⟨split_near F g.eps_le g.base low₁ le_rfl le_rfl hl (hra.trans hab.le) hbf
        (between_upper hw hm hra hab.le) (between_head hw hm hab hra hbf) k₁ k₄ both.1 both.2 hG0
        (by rw [← add_assoc]; exact cost),
      split_near F g.eps_le g.base low₁ le_rfl le_rfl hl hra (hab.le.trans hbf)
        (between_rest hw hm hab hra hbf) (between_lower hw hm hab.le hbf) k₅ k₃ both.1 both.2 hG0
        cost⟩
  have wide₂ : N₂ * A (f - r) ^ 2 ≤ N₂ * A T ^ 2 := by gcongr
  have grow : ∀ k, 0 ≤ k → err E C p H (N₁ + N₂) * k ≤ e₂ * k := fun k hk =>
    mul_le_mul_of_nonneg_right (by linarith) hk
  have low₂ := g.low hr hf (N := N₁ + N₂) (by linarith)
  have up₂ := g.up hr hf (N := N₁ + N₂) (by linarith) (by linarith)
  have env : Env X ω A (costShape X lam) B₀ C (A ρ ^ 2 / ρ) J t₁ n ε e₂ s r f z
      ((D + (N₁ + N₂)) * A T ^ 2) w x y q := by
    refine ⟨F, g.eps, small, p5, g.base, hr0, ?_, ?_, hw, ?_, ?_⟩
    · intro c d l m i j p' V' h1 h2 h3 h4 h5 h6 h7 h8 h9
      have := low₂ c d l m i j p' V' h1 h2 h3 h4 h5 h6 h7 h8 h9
      have := grow (A l) (by linarith [g.one l (g.base.trans h7)])
      linarith
    · intro c d m i j h1 h2 h3 h4 h5 h6
      obtain ⟨p', V', h7, h8⟩ := up₂ c d m i j h1 h2 h3 h4 h5 h6
      have := grow (A (d - c)) (by linarith [g.one (d - c) (g.base.trans h2)])
      exact ⟨p', V', h7, by linarith⟩
    · intro a b' m i j p' h1 h2 h3 h4 h5 h6
      obtain ⟨h7, h8⟩ := parts a b' m i j p' h1 h2 h3 h4 h5 h6
      have h9 := abs_sub_le (i:ℝ) x z
      have h10 := abs_sub_le (j:ℝ) x z
      rw [abs_sub_comm (i:ℝ) x] at h9
      rw [abs_sub_comm (j:ℝ) x] at h10
      constructor <;> linarith [both.1]
    · intro q' V' k'
      have h1 := best q' V' k'
      have h2 : K * A s ≤ e₂ * A s := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
  have bound : ∀ a b' m i j p', r ≤ a → s ≤ b' - a → b' ≤ f → Between X a b' m → m ⊆ w →
      Part X ω r w x y q a b' m i j p' → |(i:ℝ) - j| ≤ B₀ * Y * A (b' - a) ^ 2 := by
    intro a b' m i j p' h1 h2 h3 h4 h5 h6
    refine env.descend (by linarith) ?_ (fun l hl => weak l Y hl (by linarith) (by linarith))
      h1 h2 h3 h4 h5 h6
    intro a' b'' m' i' j' p'' k1 k2 k3 k4 k5 k6
    obtain ⟨h7, h8⟩ := parts a' b'' m' i' j' p'' k1 k2 k3 k4 k5 k6
    have h9 := abs_sub_le (i':ℝ) x j'
    rw [abs_sub_comm (i':ℝ) x] at h9
    have h10 : 2 * N₂ * A (f - r) ^ 2 ≤ Y * A (f - r) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [d5]
      have : 0 ≤ 21 * C * J * e₂ := by positivity
      linarith
    linarith
  exact env.conclude (by linarith) (fun l hl => weak l _ hl (by linarith) (by linarith)) bound

end OneSample

end TetrominoDeposition.Mix.Ordinary
