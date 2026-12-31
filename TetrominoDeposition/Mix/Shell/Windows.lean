/-
Le Chen. L:mix-shell, from the representatives to a field. In each window k the field agrees
with a representative that has the bounds of the tests, with a budget that grows like k. A
path is read in the first window that contains it. If the path goes far, the way out pays for
the budget of that window. A least path of the representative cannot go far, so it is a path
of the field. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.ShellTests
public import TetrominoDeposition.Mix.Shell.Splits
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (AxisZ)
open Shells (History Layer Endpoints RegularAxis IsLayer time)
open Shells.Variables (Band span right left Box box_first farthest)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- In every window there is a representative that agrees with Y and passes the tests. The budget of
the window k is u + (k + 1) log 4. -/
def Shown (A : ℝ → ℝ) (t₀ qs lam ε C : ℝ) (p : ℕ) (I : Band) (u : ℝ) (Y : AxisZ) : Prop :=
  RegularAxis Y ∧ ageClear X I Y ∧ ∀ k : ℕ, ∃ Z, RegularAxis Z ∧ ageClear X I Z ∧
    Agree X I (ageReach A t₀ I k) Y Z ∧
      ShellPassed X A t₀ qs lam ε C p I (u + ((k + 1 : ℕ) : ℝ) * Real.log 4) Z

variable {X} {A : ℝ → ℝ} {t₀ a K qs lam c R ε C u : ℝ} {p : ℕ} {I : Band} {Y Z : AxisZ}

lemma Agree.less {v w : ℝ} (h : Agree X I w Y Z) (hv : v ≤ w) : Agree X I v Y Z :=
  fun q hq => h q (hq.trans hv)

/-- A window for the sites up to w, with the budget it costs. -/
lemma Shown.window (g : Grows A t₀ a K) (H : Shown X A t₀ qs lam ε C p I u Y) (hu : 1 ≤ u)
    {w : ℝ} (hw : 0 ≤ w) : ∃ (Z : AxisZ) (u' : ℝ), RegularAxis Z ∧ ageClear X I Z ∧
      Agree X I w Y Z ∧ 1 ≤ u' ∧
      u' ≤ u + windowFactor t₀ a K * Real.log (2 + w / A (max (span I) t₀) ^ 2) ∧
        ShellPassed X A t₀ qs lam ε C p I u' Z := by
  obtain ⟨k, h1, h2⟩ := window_cover g I hw
  obtain ⟨Z, h3, h4, h5, h6⟩ := H.2.2 k
  have : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 4 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  exact ⟨Z, _, h3, h4, h5.less h1, by linarith, by linarith, h6⟩

/-- The price of a stay. It is absolute. -/
def stayPrice (t₀ a K : ℝ) : ℝ := 35 * (1 + windowFactor t₀ a K)

/-- **E:mix-58** in the field. -/
theorem shown_stay (g : Grows A t₀ a K) (H : Shown X A t₀ qs lam ε C p I u Y) (hu : 1 ≤ u)
    {b d : Layer} (hb : IsLayer none b) (hd : IsLayer none d) (hi : InShell X I b d) (x : ℤ) :
    ∃ l, Endpoints Y none b d x x l ∧ l.Confined none {x} ∧ historyCost X l ≤
      stayPrice t₀ a K * (ageBetween X b d + u + 4 * Real.log (2 + span I) +
        4 * Real.log (2 + |(x:ℝ)|)) := by
  obtain ⟨Z, u', hz, cz, he, h1, h2, h3⟩ := H.window g hu (abs_nonneg (x:ℝ))
  obtain ⟨l, ⟨⟨hv, rfl, rfl⟩, rfl, hf⟩, hc, hk⟩ := h3.stay b d hb hd hi x
  have box : Box l none |(l.start:ℝ)| := fun e h => by
    have : l.site e = l.start := hc e h
    rw [this]
    exact le_rfl
  refine ⟨l, ⟨⟨valid_agree he.symm hz H.1 cz H.2.1 hi.1 hi.2.1 box hv, rfl, rfl⟩, rfl, hf⟩, hc,
    hk.trans ?_⟩
  have α1 := g.one _ (le_max_right (span I) t₀)
  have x0 := abs_nonneg (l.start:ℝ)
  have F1 := windowFactor_ge g
  have l1 : Real.log (2 + |(l.start:ℝ)| / A (max (span I) t₀) ^ 2) ≤
      Real.log (2 + |(l.start:ℝ)|) :=
    Real.log_le_log (by positivity) (by
      gcongr
      exact div_le_self x0 (one_le_pow₀ α1))
  have l2 := log_two_add (show 0 ≤ span I from (span_pos I).le)
  have l3 := log_two_add x0
  have h0 : 0 < ageBetween X l.first l.last := mul_pos X.pos (sub_pos.2 hi.2.2)
  have h4 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ windowFactor t₀ a K by linarith)
  unfold stayPrice
  set F := windowFactor t₀ a K
  set h := ageBetween X l.first l.last
  set s := Real.log (2 + span I)
  set r := Real.log (2 + |(l.start:ℝ)|)
  have h5 : 0 ≤ F * (h + u + 4 * s + 3 * r) := by positivity
  calc 35 * (h + u' + 4 * s + 4 * r) ≤ 35 * (h + (u + F * r) + 4 * s + 4 * r) := by
        gcongr
        linarith
    _ ≤ _ := by linarith

lemma shell_length {b d : Layer} (hi : InShell X I b d) :
    0 < ageBetween X b d ∧ ageBetween X b d ≤ span I := by
  have hw : right I - left I = span I := by
    unfold Shells.Variables.right Shells.Variables.left Shells.Variables.outer
    split_ifs <;> ring
  unfold ageBetween
  exact ⟨mul_pos X.pos (sub_pos.2 hi.2.2), by linarith [hi.1, hi.2.1]⟩

lemma Grows.scale (g : Grows A t₀ a K) {h : ℝ} (hh : h ≤ span I) :
    1 ≤ A (max h t₀) ∧ A (max h t₀) ≤ A (max (span I) t₀) :=
  ⟨g.one _ (le_max_right _ _),
    g.mono (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ hh)⟩

/-- What a visit at the distance w costs, once w is large. -/
lemma Priced.away (g : Grows A t₀ a K) (pr : Priced X A t₀ qs lam c R) (hc : 0 < c) (hR : 1 ≤ R)
    {h m w T : ℝ} (h0 : 0 < h) (hh : h ≤ span I) (m0 : 0 ≤ m)
    (hw : 2 * m + 4 + 2 * R * A (max (span I) t₀) ^ 2 ≤ w)
    (far : ∀ e : ℝ, |e| ≤ w - m - 2 → costShape X lam h e ≤ T) :
    c * (w / A (max (span I) t₀) ^ 2) * A (max h t₀) / 2 ≤ T := by
  obtain ⟨a1, a2⟩ := g.scale hh
  set α := A (max (span I) t₀)
  have α1 : 1 ≤ α := a1.trans a2
  have q : A (max h t₀) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
  have ew : |w / 2| = w / 2 := abs_of_nonneg (by nlinarith [sq_nonneg α])
  have w0 : 0 ≤ w / 2 := ew ▸ abs_nonneg _
  have Rq := mul_le_mul_of_nonneg_left q (show 0 ≤ R by linarith)
  have h1 := pr.gain h (w / 2) h0 (by rw [ew]; linarith)
  have h2 := far (w / 2) (by rw [ew]; nlinarith [sq_nonneg α])
  rw [ew] at h1
  have h3 : c * (w / 2) ≤ T * A (max h t₀) := h1.trans (by gcongr)
  have h4 : w / α ^ 2 * A (max h t₀) ^ 2 ≤ w := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left q (by linarith)
  refine le_of_mul_le_mul_right ?_ (show 0 < A (max h t₀) by linarith)
  calc c * (w / α ^ 2) * A (max h t₀) / 2 * A (max h t₀)
      = c / 2 * (w / α ^ 2 * A (max h t₀) ^ 2) := by ring
    _ ≤ c / 2 * w := by gcongr
    _ ≤ _ := by linarith

/-- The factor of a window is at least one, from the constants alone. -/
lemma windowFactor_one (ha : 0 < a) (ht : 1 ≤ t₀) (hK : 1 ≤ K) : 1 ≤ windowFactor t₀ a K :=
  windowFactor_ge (A := fun s => s ^ a) (a := a) (K := K)
    ⟨ht, ha, hK, fun s hs => Real.one_le_rpow (ht.trans hs) ha.le,
      fun s hs t _ hst => Real.rpow_le_rpow (by linarith [mem_Ici.1 hs]) hst ha.le,
      fun s t hs hst => by
        have s0 : 0 < s := by linarith
        rw [Real.div_rpow (by linarith) s0.le, div_mul_cancel₀ _ (by positivity)]
        exact le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hK⟩

lemma pieceFactor_one (ha : 0 < a) (ht : 1 ≤ t₀) (hK : 1 ≤ K) (hC : 1 ≤ C) :
    1 ≤ pieceFactor p t₀ a K C := by
  have h1 : (1:ℝ) ≤ (1 + p / a) ^ p := one_le_pow₀ (by
    have : (0:ℝ) ≤ p / a := by positivity
    linarith)
  exact one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_rpow ht ha.le)) hK)

lemma budget_nonneg (g : Grows A t₀ a K) (hu : 1 ≤ u) {h : ℝ} {x y : ℤ} :
    0 ≤ costBudget A t₀ (span I) u 0 h x y := by
  have s0 := span_pos I
  have α1 := g.one _ (le_max_right (span I) t₀)
  have h1 := log_two_add (show 0 ≤ span I / max 1 h by positivity)
  have h2 := log_two_add (show 0 ≤ min |(x:ℝ) - 0| |(y:ℝ) - 0| / A (max (span I) t₀) ^ 2 by
    positivity)
  unfold costBudget
  linarith

lemma near_log {r μ : ℝ} (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hR : 1 ≤ R) (h : r ≤ 2 * μ + 4 + 2 * R) :
    Real.log (2 + r) ≤ Real.log (3 + R) + Real.log (2 + μ) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have := mul_nonneg (show 0 ≤ R by linarith) hμ
  linarith

/-- **The lower bound of E:mix-57** in a field, with a constant common to all fractions. -/
theorem shown_lower (p : ℕ) {t₀ a K C c R ε : ℝ} (ha : 0 < a) (ht : 1 ≤ t₀) (hK : 1 ≤ K)
    (hp : 1 ≤ p) (hC : 1 ≤ C) (hc : 0 < c) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ)
      (qs lam : ℝ), Grows A t₀ a K → Priced X A t₀ qs lam c R → ∀ (I : Band) (u : ℝ) (Y : AxisZ),
        1 ≤ u → Shown X A t₀ qs lam (ε / 2) C p I u Y →
          ∀ l : History, l.Valid Y none → InShell X I l.first l.last →
            let h := ageBetween X l.first l.last
            (1 - ε) * costShape X lam h ((l.finish:ℝ) - l.start) - C' * A (max h t₀) *
              costBudget A t₀ (span I) u 0 h l.start l.finish ^ p ≤ historyCost X l := by
  obtain ⟨F, hF⟩ : ∃ F, F = windowFactor t₀ a K := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = pieceFactor p t₀ a K C := ⟨_, rfl⟩
  have F1 : 1 ≤ F := hF ▸ windowFactor_one ha ht hK
  have P1 : 1 ≤ P := hP ▸ pieceFactor_one ha ht hK hC
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * P := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by linarith
  obtain ⟨K₁, k1, ab1⟩ := absorb p (B := 1 + F) (δ := ε * c / (4 * E)) (by linarith)
    (by positivity)
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ = Real.log (3 + R) := ⟨_, rfl⟩
  have l0 : 0 ≤ l₀ := hl₀ ▸ Real.log_nonneg (by linarith)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = ((1 + F) * (1 + l₀)) ^ p := ⟨_, rfl⟩
  have k2 : 1 ≤ K₂ := hK₂ ▸ one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
    (by linarith))
  have q1 : 1 ≤ E * K₁ := one_le_mul_of_one_le_of_one_le E1 k1
  have q2 : 1 ≤ E * K₂ := one_le_mul_of_one_le_of_one_le E1 k2
  obtain ⟨C', hC'⟩ : ∃ C', C' = E * K₁ + E * K₂ := ⟨_, rfl⟩
  have c1 : E * K₁ ≤ C' := by linarith
  have c2 : E * K₂ ≤ C' := by linarith
  refine ⟨C', by linarith, ?_⟩
  intro S _ X A qs lam g pr I u Y hu H
  obtain ⟨α, hα⟩ : ∃ α, α = A (max (span I) t₀) := ⟨_, rfl⟩
  have α1 : 1 ≤ α := hα ▸ g.one _ (le_max_right _ _)
  have s0 := span_pos I
  intro l hv hi
  obtain ⟨h, eh⟩ : ∃ h, h = ageBetween X l.first l.last := ⟨_, rfl⟩
  dsimp only
  rw [← eh]
  obtain ⟨h0, h1⟩ := shell_length hi
  rw [← eh] at h0 h1
  obtain ⟨a1, a2⟩ := g.scale h1
  rw [← hα] at a2
  obtain ⟨b, hb, box⟩ := farthest hv
  obtain ⟨Z, u', hz, cz, he, u1, u2, pass⟩ := H.window g hu (abs_nonneg (l.site b:ℝ))
  have hvz := valid_agree he H.1 hz H.2.1 cz hi.1 hi.2.1 box hv
  obtain ⟨T, hT, far, low⟩ := far_lower hz g pr hC hp u1 pass.costs hvz hi hb box
  rw [← eh] at hT far
  rw [← eh, ← hP, ← hE, ← hα] at low
  rw [← hα, ← hF] at u2
  have mw : min |(l.start:ℝ)| |(l.finish:ℝ)| ≤ |(l.site b:ℝ)| :=
    min_le_of_left_le (box_first hv box)
  have m0 : 0 ≤ min |(l.start:ℝ)| |(l.finish:ℝ)| := le_min (abs_nonneg _) (abs_nonneg _)
  simp only [costBudget, sub_zero, ← hα]
  set m := min |(l.start:ℝ)| |(l.finish:ℝ)|
  set w := |(l.site b:ℝ)|
  have w0 : 0 ≤ w := m0.trans mw
  have r0 : 0 ≤ w / α ^ 2 := by positivity
  have μ0 : 0 ≤ m / α ^ 2 := by positivity
  have v0 := log_two_add (show 0 ≤ span I / max 1 h by positivity)
  set v := Real.log (2 + span I / max 1 h)
  have lr := log_two_add r0
  have lμ := log_two_add μ0
  have Φ0 := shape_nonneg X ((l.finish:ℝ) - l.start) pr.slope h0.le
  set Φ := costShape X lam h ((l.finish:ℝ) - l.start)
  have T0 : 0 ≤ T := Φ0.trans hT
  have e1 : (1 - ε) * Φ ≤ (1 - ε) * T := mul_le_mul_of_nonneg_left hT (by linarith)
  have e2 : u' + v + Real.log (2 + w / α ^ 2) ≤
      (1 + F) * (u + v + Real.log (2 + w / α ^ 2)) := by
    have := mul_nonneg (show 0 ≤ F by linarith) (show 0 ≤ u + v by linarith)
    linarith
  have e3 := pow_le_pow_left₀ (by linarith) e2 p
  have A0 : 0 ≤ A (max h t₀) := by linarith
  have C0 : 0 ≤ C' := by linarith
  have EA : 0 ≤ E * A (max h t₀) := mul_nonneg (by linarith) (by linarith)
  have e4 := mul_le_mul_of_nonneg_left e3 EA
  have V1 : 1 ≤ u + v + Real.log (2 + m / α ^ 2) := by linarith
  rcases le_total (2 * m + 4 + 2 * R * α ^ 2) w with hw | hw
  · -- the visit pays
    have h2 := pr.away g hc hR h0 h1 m0 (hα ▸ hw) far
    rw [← hα] at h2
    have h3 := mul_le_mul_of_nonneg_left (ab1 (u + v) (w / α ^ 2) (by linarith) r0) EA
    have h4 : (u + v) ^ p ≤ (u + v + Real.log (2 + m / α ^ 2)) ^ p :=
      pow_le_pow_left₀ (by linarith) (by linarith) p
    have h5 : E * A (max h t₀) * (K₁ * (u + v) ^ p) ≤
        C' * A (max h t₀) * (u + v + Real.log (2 + m / α ^ 2)) ^ p := by
      calc E * A (max h t₀) * (K₁ * (u + v) ^ p) = E * K₁ * A (max h t₀) * (u + v) ^ p := by
            ring
        _ ≤ _ := by gcongr
    have h6 : E * A (max h t₀) * (ε * c / (4 * E) * (w / α ^ 2)) =
        ε / 2 * (c * (w / α ^ 2) * A (max h t₀) / 2) := by
      field_simp
      ring
    have h7 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ε / 2 by linarith)
    rw [← h6] at h7
    rw [mul_add _ (K₁ * _)] at h3
    linarith
  · -- the window is not larger than the budget
    have h3 : Real.log (2 + w / α ^ 2) ≤ l₀ + Real.log (2 + m / α ^ 2) := by
      rw [hl₀]
      refine near_log r0 μ0 hR ?_
      have q1 : 1 ≤ α ^ 2 := one_le_pow₀ α1
      have q2 : m / α ^ 2 * α ^ 2 = m := by field_simp
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h4 : (1 + F) * (u + v + Real.log (2 + w / α ^ 2)) ≤
        (1 + F) * (1 + l₀) * (u + v + Real.log (2 + m / α ^ 2)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := mul_le_mul_of_nonneg_left V1 l0
      linarith
    have h5 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h4 p
    rw [mul_pow ((1 + F) * (1 + l₀)), ← hK₂] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 EA
    have h7 : E * A (max h t₀) * (K₂ * (u + v + Real.log (2 + m / α ^ 2)) ^ p) ≤
        C' * A (max h t₀) * (u + v + Real.log (2 + m / α ^ 2)) ^ p := by
      calc _ = E * K₂ * A (max h t₀) * (u + v + Real.log (2 + m / α ^ 2)) ^ p := by ring
        _ ≤ _ := by gcongr
    have h8 := mul_nonneg hε.le T0
    linarith

/-- A path whose cost is that of the upper bound stays in the window r A², when r is large against
the displacement, the nearer end and a power of the budget. A longer way out would cost more. -/
theorem least_stays (g : Grows A t₀ a K) (pr : Priced X A t₀ qs lam c R) (hp : 1 ≤ p)
    (hC : 1 ≤ C) (hc : 0 < c) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε < 1 / 4) {E F K₃ N : ℝ}
    (hE : E = 2 * pieceFactor p t₀ a K C) (E1 : 1 ≤ E) (F0 : 0 ≤ F) (k3 : 1 ≤ K₃)
    (ab3 : ∀ V r : ℝ, 1 ≤ V → 0 ≤ r → ((1 + F) * (V + Real.log (2 + r))) ^ p ≤
      K₃ * V ^ p + c / (16 * (E + C)) * r) (hN : N = 8 * ((E + C) * K₃) / c) {u' : ℝ}
    (hu : 1 ≤ u) (u1 : 1 ≤ u') (hz : RegularAxis Z)
    (H : ShellCosts X A t₀ qs lam (ε / 2) C p I u' Z) {l : History} (hv : l.Valid Z none)
    (hi : InShell X I l.first l.last) {e : Layer} (on : l.On none e)
    (box : Box l none |(l.site e:ℝ)|) {h m z v r α Φ : ℝ} (eh : h = ageBetween X l.first l.last)
    (hα : α = A (max (span I) t₀)) (hv' : v = Real.log (2 + span I / max 1 h))
    (hm : m = min |(l.start:ℝ)| |(l.finish:ℝ)|) (hz' : z = |(l.finish:ℝ) - l.start|)
    (hΦ : Φ = costShape X lam h ((l.finish:ℝ) - l.start))
    (u2 : u' ≤ u + F * Real.log (2 + r))
    (hr : 8 * (z / α ^ 2) + 2 * (m / α ^ 2) + 4 + 2 * R +
      N * (u + v + Real.log (2 + m / α ^ 2)) ^ p ≤ r)
    (up : historyCost X l ≤ (1 + ε / 2) * Φ +
      C * A (max h t₀) * (u' + v + Real.log (2 + m / α ^ 2)) ^ p) :
    |(l.site e:ℝ)| ≤ r * α ^ 2 := by
  have s0 := span_pos I
  have α1 : 1 ≤ α := hα ▸ g.one _ (le_max_right _ _)
  obtain ⟨h0, h1⟩ := shell_length hi
  rw [← eh] at h0 h1
  obtain ⟨a1, a2⟩ := g.scale h1
  have q1 : 1 ≤ α ^ 2 := one_le_pow₀ α1
  have N0 : 0 ≤ N := hN ▸ by positivity
  have m0 : 0 ≤ m := hm ▸ le_min (abs_nonneg _) (abs_nonneg _)
  have z0 : 0 ≤ z := hz' ▸ abs_nonneg _
  have μ0 : 0 ≤ m / α ^ 2 := by positivity
  have ζ0 : 0 ≤ z / α ^ 2 := by positivity
  have v0 : 1 / 2 ≤ v := hv' ▸ log_two_add (show 0 ≤ span I / max 1 h by positivity)
  have lμ := log_two_add μ0
  have Φ0 : 0 ≤ Φ := hΦ ▸ shape_nonneg X _ pr.slope h0.le
  obtain ⟨V, hV⟩ : ∃ V, V = u + v + Real.log (2 + m / α ^ 2) := ⟨_, rfl⟩
  rw [← hV] at hr
  have V1 : 1 ≤ V := by linarith
  have r0 : 0 ≤ r := le_trans (by positivity) hr
  have A0 : 0 ≤ A (max h t₀) := by linarith
  by_contra hn
  rw [not_le] at hn
  obtain ⟨T, -, far, low⟩ := far_lower hz g pr hC hp u1 H hv hi on box
  rw [← eh] at far low
  rw [← hm] at far
  rw [← hE, ← hα, ← hv'] at low
  have mw : m ≤ |(l.site e:ℝ)| := hm ▸ min_le_of_left_le (box_first hv box)
  set w := |(l.site e:ℝ)|
  have rw' : r < w / α ^ 2 := (lt_div_iff₀ (by positivity)).2 hn
  have w0 : 0 ≤ w := m0.trans mw
  have eμ : m / α ^ 2 * α ^ 2 = m := by field_simp
  have eζ : z / α ^ 2 * α ^ 2 = z := by field_simp
  have big : 8 * z + 2 * m + 4 + 2 * R * α ^ 2 ≤ w := by
    have : 0 ≤ N * V ^ p * α ^ 2 := by positivity
    have e := mul_le_mul_of_nonneg_right hr (show 0 ≤ α ^ 2 by linarith)
    linarith
  have t1 := pr.away g hc hR h0 h1 m0 (by rw [← hα]; linarith) far
  rw [← hα] at t1
  have t2 : 4 * Φ ≤ T := by
    have Rq : 0 ≤ R * α ^ 2 := by positivity
    have k : |4 * ((l.finish:ℝ) - l.start)| = 4 * z := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), hz']
    rw [hΦ]
    exact (shape_super X pr.slope h0.le (by norm_num) (hz' ▸ k.ge)).trans
      (far _ (by rw [k]; linarith))
  have lw : Real.log (2 + r) ≤ Real.log (2 + w / α ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have lm : Real.log (2 + m / α ^ 2) ≤ Real.log (2 + w / α ^ 2) :=
    Real.log_le_log (by linarith) (by gcongr)
  have t3 : u' + v + Real.log (2 + w / α ^ 2) ≤
      (1 + F) * (u + v + Real.log (2 + w / α ^ 2)) := by
    have k1 := mul_nonneg (show 0 ≤ F by linarith) (show 0 ≤ u + v by linarith)
    have k2 := mul_le_mul_of_nonneg_left lw (show 0 ≤ F by linarith)
    linarith
  have t4 := (pow_le_pow_left₀ (by linarith) t3 p).trans
    (ab3 (u + v) (w / α ^ 2) (by linarith) (by positivity))
  have t5 : (u' + v + Real.log (2 + m / α ^ 2)) ^ p ≤
      (u' + v + Real.log (2 + w / α ^ 2)) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  have t6 : (u + v) ^ p ≤ V ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
  set W := (u' + v + Real.log (2 + w / α ^ 2)) ^ p
  have t7 : (E + C) * W ≤ (E + C) * K₃ * V ^ p + c * (w / α ^ 2) / 16 := by
    calc (E + C) * W ≤ (E + C) * (K₃ * V ^ p + c / (16 * (E + C)) * (w / α ^ 2)) := by
          gcongr
          exact t4.trans (by gcongr)
      _ = _ := by field_simp
  have t8 := mul_le_mul_of_nonneg_left t7 (show 0 ≤ A (max h t₀) by linarith)
  have t9 : C * A (max h t₀) * (u' + v + Real.log (2 + m / α ^ 2)) ^ p ≤
      C * A (max h t₀) * W := by gcongr
  have T0 : 0 ≤ T := by linarith
  have t10 : ε / 2 * T ≤ 1 / 8 * T := mul_le_mul_of_nonneg_right (by linarith) T0
  have t11 : ε / 2 * Φ ≤ 1 / 8 * Φ := mul_le_mul_of_nonneg_right (by linarith) Φ0
  -- so the distance is at most N V^p
  have t12 : A (max h t₀) * (c * (w / α ^ 2)) ≤
      A (max h t₀) * (8 * ((E + C) * K₃) * V ^ p) := by
    have k : 0 ≤ A (max h t₀) * ((E + C) * K₃ * V ^ p) := by positivity
    linarith
  have t13 := le_of_mul_le_mul_left t12 (by linarith)
  have t14 : w / α ^ 2 ≤ N * V ^ p := by
    rw [hN, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have : 0 ≤ 8 * (z / α ^ 2) + 2 * (m / α ^ 2) + 4 + 2 * R := by positivity
  linarith

/-- The shape pays for a small multiple of the displacement, up to the error. -/
lemma Priced.pays (g : Grows A t₀ a K) (pr : Priced X A t₀ qs lam c R) (hc : 0 < c) (hR : 1 ≤ R)
    (hε : 0 < ε) {h δ W x : ℝ} (h0 : 0 < h) (h1 : h ≤ span I) (δ1 : δ ≤ 1 / 2)
    (δ2 : δ ≤ ε * c / 2) (hW : 1 ≤ W) :
    δ * (|x| / A (max (span I) t₀) ^ 2) * A (max h t₀) ≤
      ε / 2 * costShape X lam h x + R * W * A (max h t₀) := by
  obtain ⟨a1, a2⟩ := g.scale h1
  set α := A (max (span I) t₀)
  have α1 : 1 ≤ α := a1.trans a2
  have Φ0 := shape_nonneg X x pr.slope h0.le
  have z0 := abs_nonneg x
  have ζ0 : 0 ≤ |x| / α ^ 2 := by positivity
  have q : A (max h t₀) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
  rcases le_total (R * A (max h t₀) ^ 2) |x| with k | k
  · have k1 := pr.gain h _ h0 k
    have k2 : |x| / α ^ 2 * A (max h t₀) ^ 2 ≤ |x| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      gcongr
    have k3 : c * (|x| / α ^ 2 * A (max h t₀)) ≤ costShape X lam h x := by
      refine le_of_mul_le_mul_right ?_ (show 0 < A (max h t₀) by linarith)
      calc _ = c * (|x| / α ^ 2 * A (max h t₀) ^ 2) := by ring
        _ ≤ c * |x| := by gcongr
        _ ≤ _ := k1
    have k4 : 0 ≤ R * W * A (max h t₀) := by positivity
    calc δ * (|x| / α ^ 2) * A (max h t₀) ≤ ε * c / 2 * (|x| / α ^ 2) * A (max h t₀) := by
          gcongr
      _ = ε / 2 * (c * (|x| / α ^ 2 * A (max h t₀))) := by ring
      _ ≤ ε / 2 * costShape X lam h x := by gcongr
      _ ≤ _ := by linarith
  · have k1 : |x| / α ^ 2 ≤ R := by
      rw [div_le_iff₀ (by positivity)]
      exact k.trans (by gcongr)
    have k2 : δ * (|x| / α ^ 2) ≤ 1 * R :=
      mul_le_mul (δ1.trans (by norm_num)) k1 ζ0 zero_le_one
    have k3 : 1 * R ≤ R * W := by nlinarith
    have k4 := mul_le_mul_of_nonneg_right (k2.trans k3) (show 0 ≤ A (max h t₀) by linarith)
    have k5 : 0 ≤ ε / 2 * costShape X lam h x := by positivity
    linarith

/-- **The upper bound of E:mix-57** in a field, with a constant common to all fractions. -/
theorem shown_upper (p : ℕ) {t₀ a K C c R ε : ℝ} (ha : 0 < a) (ht : 1 ≤ t₀) (hK : 1 ≤ K)
    (hp : 1 ≤ p) (hC : 1 ≤ C) (hc : 0 < c) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ)
      (qs lam : ℝ), Grows A t₀ a K → Priced X A t₀ qs lam c R → ∀ (I : Band) (u : ℝ) (Y : AxisZ),
        1 ≤ u → Shown X A t₀ qs lam (ε / 2) C p I u Y →
          ∀ b d, IsLayer none b → IsLayer none d → InShell X I b d → ∀ x y : ℤ,
            let h := ageBetween X b d
            let V := costBudget A t₀ (span I) u 0 h x y
            |(y:ℝ) - x| ≤ qs * h → C' * V ^ p ≤ h → ∃ l, Endpoints Y none b d x y l ∧
              historyCost X l ≤ (1 + ε) * costShape X lam h ((y:ℝ) - x) +
                C' * A (max h t₀) * V ^ p := by
  obtain ⟨F, hF⟩ : ∃ F, F = windowFactor t₀ a K := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = pieceFactor p t₀ a K C := ⟨_, rfl⟩
  have F1 : 1 ≤ F := hF ▸ windowFactor_one ha ht hK
  have P1 : 1 ≤ P := hP ▸ pieceFactor_one ha ht hK hC
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * P := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by linarith
  obtain ⟨K₃, k3, ab3⟩ := absorb p (B := 1 + F) (δ := c / (16 * (E + C))) (by linarith)
    (by positivity)
  obtain ⟨N, hN⟩ : ∃ N, N = 8 * ((E + C) * K₃) / c := ⟨_, rfl⟩
  have N0 : 0 ≤ N := hN ▸ by positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 20 + 2 * R + N := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by linarith
  have lM := Real.log_nonneg M1
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + F * (Real.log M + p + 1) := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by
    have : 0 ≤ F * (Real.log M + p + 1) := by positivity
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 2) (ε * c / 2) := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ by positivity
  have δ1 : δ ≤ 1 / 2 := hδ ▸ min_le_left _ _
  have δ2 : δ ≤ ε * c / 2 := hδ ▸ min_le_right _ _
  obtain ⟨K₄, k4, ab4⟩ := absorb p (B := G) (δ := δ / C) G1 (by positivity)
  have CK : 1 ≤ C * K₄ := one_le_mul_of_one_le_of_one_le hC k4
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 * (C * K₄) + R := ⟨_, rfl⟩
  have c3 : 2 * (C * K₄) + R ≤ C' := hC'.ge
  refine ⟨C', by linarith, ?_⟩
  intro S _ X A qs lam g pr I u Y hu H
  obtain ⟨α, hα⟩ : ∃ α, α = A (max (span I) t₀) := ⟨_, rfl⟩
  have α1 : 1 ≤ α := hα ▸ g.one _ (le_max_right _ _)
  have s0 := span_pos I
  intro b d hb hd hi x y
  obtain ⟨h, eh⟩ : ∃ h, h = ageBetween X b d := ⟨_, rfl⟩
  dsimp only
  rw [← eh]
  intro hd' hh
  obtain ⟨h0, h1⟩ := shell_length hi
  rw [← eh] at h0 h1
  obtain ⟨a1, a2⟩ := g.scale h1
  rw [← hα] at a2
  simp only [costBudget, sub_zero, ← hα] at hh ⊢
  have m0 : 0 ≤ min |(x:ℝ)| |(y:ℝ)| := le_min (abs_nonneg _) (abs_nonneg _)
  set m := min |(x:ℝ)| |(y:ℝ)| with hm
  set z := |(y:ℝ) - x|
  have z0 : 0 ≤ z := abs_nonneg _
  have μ0 : 0 ≤ m / α ^ 2 := by positivity
  have ζ0 : 0 ≤ z / α ^ 2 := by positivity
  have q1 : 1 ≤ α ^ 2 := one_le_pow₀ α1
  have v0 := log_two_add (show 0 ≤ span I / max 1 h by positivity)
  set v := Real.log (2 + span I / max 1 h)
  have lμ := log_two_add μ0
  have lζ := log_two_add ζ0
  set V := u + v + Real.log (2 + m / α ^ 2) with hV
  have V1 : 1 ≤ V := by linarith
  have Vp : 1 ≤ V ^ p := one_le_pow₀ V1
  set r := 8 * (z / α ^ 2) + 2 * (m / α ^ 2) + 4 + 2 * R + N * V ^ p with hr
  have r0 : 0 ≤ r := by positivity
  obtain ⟨Z, u', hz, cz, he, u1, u2, pass⟩ := H.window g hu (w := r * α ^ 2) (by positivity)
  rw [← hα, ← hF, mul_div_cancel_right₀ _ (by positivity)] at u2
  -- the budget in the window
  have b1 : Real.log (2 + r) ≤ (Real.log M + p + 1) * (V + Real.log (2 + z / α ^ 2)) := by
    have k : 2 + r ≤ M * V ^ p * ((2 + m / α ^ 2) * (2 + z / α ^ 2)) := by
      set s := (2 + m / α ^ 2) * (2 + z / α ^ 2) with hs
      have s1 : 4 + 2 * (m / α ^ 2) + 2 * (z / α ^ 2) ≤ s := by
        have := mul_nonneg μ0 ζ0
        rw [hs]
        linarith
      have s2 : s ≤ V ^ p * s := le_mul_of_one_le_left (by linarith) Vp
      have s3 : 2 * R * 1 ≤ 2 * R * (V ^ p * s) := by
        gcongr
        linarith
      have s4 : N * V ^ p ≤ N * V ^ p * s := le_mul_of_one_le_right (by positivity) (by linarith)
      rw [hr, hM]
      linarith
    have k' := Real.log_le_log (by linarith) k
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow] at k'
    have k1 : Real.log V ≤ V := Real.log_le_self (by linarith)
    have k2 : p * Real.log V ≤ p * V := by gcongr
    have k3 : 0 ≤ (Real.log M + p) * Real.log (2 + z / α ^ 2) := by positivity
    have k4 : Real.log M * 1 ≤ Real.log M * V := by gcongr
    linarith
  have b2 : u' + v + Real.log (2 + m / α ^ 2) ≤ G * (V + Real.log (2 + z / α ^ 2)) := by
    have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ F by linarith)
    rw [hG]
    linarith
  have b3 := (pow_le_pow_left₀ (by linarith) b2 p).trans (ab4 V _ V1 ζ0)
  have b4 : C * (u' + v + Real.log (2 + m / α ^ 2)) ^ p ≤
      C * K₄ * V ^ p + δ * (z / α ^ 2) := by
    calc _ ≤ C * (K₄ * V ^ p + δ / C * (z / α ^ 2)) := by gcongr
      _ = _ := by field_simp
  have z1 : z / α ^ 2 ≤ h := (div_le_self z0 q1).trans
    (hd'.trans (mul_le_of_le_one_left h0.le pr.speed))
  have b5 : C * (u' + v + Real.log (2 + m / α ^ 2)) ^ p ≤ h := by
    have k1 : δ * (z / α ^ 2) ≤ 1 / 2 * h :=
      mul_le_mul δ1 z1 ζ0 (by norm_num)
    have k2 : 2 * (C * K₄) * V ^ p ≤ C' * V ^ p := by
      gcongr
      linarith
    linarith
  obtain ⟨l, ⟨⟨hv, fb, fd⟩, fx, fy⟩, up⟩ := pass.costs.upper b d hb hd hi x y
    (by rw [abs_sub_comm, ← eh]; exact hd')
    (by simpa only [costBudget, sub_zero, ← eh, ← hα] using b5)
  simp only [costBudget, sub_zero, ← eh, ← hα] at up
  rw [← hm, ← pr.phi h _ h0 (by rwa [abs_sub_comm]), ← neg_sub (y:ℝ),
    shape_neg X pr.slope h0.le] at up
  have Φ0 := shape_nonneg X ((y:ℝ) - x) pr.slope h0.le
  set Φ := costShape X lam h ((y:ℝ) - x) with hΦ
  -- the path stays in the window
  obtain ⟨e, on, box⟩ := farthest hv
  have hi' : InShell X I l.first l.last := by rw [fb, fd]; exact hi
  have stays : |(l.site e:ℝ)| ≤ r * α ^ 2 :=
    least_stays g pr hp hC hc hR hε hε' (hP ▸ hE) E1 (by linarith) k3 ab3 hN hu u1 hz pass.costs hv
      hi' on box (by rw [fb, fd]; exact eh) hα rfl (by rw [fx, fy]) (by rw [fx, fy]) rfl u2 hr.ge
      (by rw [fx, fy]; exact up)
  have box' : Box l none (r * α ^ 2) := fun e' h' => (box e' h').trans stays
  refine ⟨l, ⟨⟨valid_agree he.symm hz H.1 cz H.2.1 hi'.1 hi'.2.1 box' hv, fb, fd⟩, fx, fy⟩,
    up.trans ?_⟩
  have pay := pr.pays g hc hR hε h0 h1 δ1 δ2 Vp (x := (y:ℝ) - x)
  rw [← hα] at pay
  have f1 := mul_le_mul_of_nonneg_right b4 (show 0 ≤ A (max h t₀) by linarith)
  have f2 : (C * K₄ + R) * (V ^ p * A (max h t₀)) ≤ C' * (V ^ p * A (max h t₀)) := by
    gcongr
    linarith
  linarith

/-- All the bounds of the shell for a field that is shown by representatives. The constant depends
on the exponent, the accuracy and the constants of the inputs, not on the space, the fraction or
the shell. -/
theorem window_bounds (p : ℕ) {t₀ a K C c R ε : ℝ} (ha : 0 < a) (ht : 1 ≤ t₀) (hK : 1 ≤ K)
    (hp : 1 ≤ p) (hC : 1 ≤ C) (hc : 0 < c) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ)
      (qs lam : ℝ), Grows A t₀ a K → Priced X A t₀ qs lam c R → ∀ (I : Band) (u : ℝ) (Y : AxisZ),
        1 ≤ u → Shown X A t₀ qs lam (ε / 2) C p I u Y →
          ShellBound X A t₀ qs lam ε C' (stayPrice t₀ a K) p I u Y := by
  obtain ⟨C₁, h1, H₁⟩ := shown_lower.{v} p ha ht hK hp hC hc hR hε hε'
  obtain ⟨C₂, h2, H₂⟩ := shown_upper.{v} p ha ht hK hp hC hc hR hε hε'
  refine ⟨C₁ + C₂, by linarith, fun S _ X A qs lam g pr I u Y hu H =>
    ⟨fun l hv hi => ?_, fun b d hb hd hi x y => ?_, fun b d hb hd hi x =>
      shown_stay g H hu hb hd hi x⟩⟩
  · have h := H₁ S X A qs lam g pr I u Y hu H l hv hi
    dsimp only at h ⊢
    refine le_trans (sub_le_sub_left ?_ _) h
    have V0 : 0 ≤ costBudget A t₀ (span I) u 0 (ageBetween X l.first l.last) l.start l.finish :=
      budget_nonneg g hu
    have := g.one _ (le_max_right (ageBetween X l.first l.last) t₀)
    gcongr
    linarith
  · have h := H₂ S X A qs lam g pr I u Y hu H b d hb hd hi x y
    dsimp only at h ⊢
    intro hz hh
    have V0 : 0 ≤ costBudget A t₀ (span I) u 0 (ageBetween X b d) x y := budget_nonneg g hu
    have := g.one _ (le_max_right (ageBetween X b d) t₀)
    obtain ⟨l, hl, hk⟩ := h hz (le_trans (by gcongr; linarith) hh)
    refine ⟨l, hl, hk.trans ?_⟩
    gcongr
    linarith

end TetrominoDeposition.Mix.Shell
