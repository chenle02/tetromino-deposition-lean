/-
Le Chen. Proof. On one realization the cost comparison P:tt-cost gives the estimates used
between neighbouring sites. The range of the paths follows from the lower cost bound, since
rewards are nonnegative. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Repeat.Terminal
public import TetrominoDeposition.Shells.Interior.SlabCost
public import TetrominoDeposition.Shells.Variables.ScaleRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Repeat

open Cell (AxisZ)
open Variables (join_endpoints cost_join stay Scales Shape)
open CuttingPlanarity (cutting)
open Interior (allowance CostComparison)

variable {X : AxisZ} {S : Scales} {F : Shape} {w : ℝ → ℝ}
  {B₀ v a s L δ ε e κ K q β C u Λ y₀ R₀ R₁ : ℝ} {k : ℕ}

/-- Wait before and after the path. -/
lemma widen (hX : RegularAxis X) {c d b₁ b₂ : Layer} {x y : ℤ} {p : History}
    (h : Endpoints X none c d x y p) (h₁ : IsLayer none b₁) (h₂ : IsLayer none b₂)
    (hc : b₁ ≤ c) (hd : d ≤ b₂) :
    ∃ p', Endpoints X none b₁ b₂ x y p' ∧
      p'.cost v ≤ p.cost v + v*((time b₂ - time b₁) - (time d - time c)) := by
  have lc : IsLayer none c := h.1.2.1 ▸ h.1.1.1
  have ld : IsLayer none d := h.1.2.2 ▸ h.1.1.2.1
  obtain ⟨p₁, e₁, c₁⟩ := stay hX h₁ lc hc x v
  obtain ⟨p₂, e₂, c₂⟩ := stay hX ld h₂ hd y v
  have e₃ := join_endpoints (cutting X) e₁ h
  refine ⟨_, join_endpoints (cutting X) e₃ e₂, ?_⟩
  rw [cost_join v (e₃.1.2.2.trans e₂.1.2.1.symm), cost_join v (e₁.1.2.2.trans h.1.2.1.symm)]
  linarith

lemma allowance_bound (hu : 1 ≤ u) (hs : 0 ≤ s) (hW : 0 < S.errW s)
    (hΛ : u + Real.log (2+s) + Real.log (2 + R₁/S.errW s) ≤ Λ) {h : ℝ} {i j : ℤ}
    (hi : |(i:ℝ)-y₀| ≤ R₁) :
    0 ≤ allowance S s y₀ u h i j ∧ allowance S s y₀ u h i j ≤ Λ := by
  have h1 : (0:ℝ) < max 1 h := lt_max_of_lt_left one_pos
  have h2 : s / max 1 h ≤ s := div_le_self hs (le_max_left _ _)
  have h3 : 0 ≤ s / max 1 h := by positivity
  have h4 : 0 ≤ min |(i:ℝ)-y₀| |(j:ℝ)-y₀| / S.errW s := by positivity
  have h5 : min |(i:ℝ)-y₀| |(j:ℝ)-y₀| / S.errW s ≤ R₁/S.errW s :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans hi) hW.le
  have l1 := Real.log_nonneg (by linarith : 1 ≤ 2 + s / max 1 h)
  have l2 := Real.log_nonneg
    (by linarith : 1 ≤ 2 + min |(i:ℝ)-y₀| |(j:ℝ)-y₀| / S.errW s)
  have l3 := Real.log_le_log (by linarith) (by linarith : 2 + s / max 1 h ≤ 2+s)
  have l4 := Real.log_le_log (by linarith)
    (by linarith : 2 + min |(i:ℝ)-y₀| |(j:ℝ)-y₀| / S.errW s ≤ 2 + R₁/S.errW s)
  unfold allowance
  constructor <;> linarith

/-- The estimates of `Local` on the event of P:tt-cost. -/
theorem local_of_cost (hX : RegularAxis X) (f : F.Valid S w B₀) (h : S.Physical w)
    (hc : CostComparison S v F ε C k a s y₀ u X) (hP : Price F.Φ K q β)
    (hv : 0 ≤ v) (hβ : 0 < β) (hε : 0 ≤ ε) (hε' : ε ≤ 1/4) (hC : 0 ≤ C) (hu : 1 ≤ u)
    (hδ : 0 < δ) (hδL : δ ≤ L) (hLs : L+2 ≤ s) (hκ : κ ≤ F.q) (hR0 : 0 ≤ R₁) (hR : R₀ ≤ R₁)
    (hΛ : u + Real.log (2+s) + Real.log (2 + R₁/S.errW s) ≤ Λ)
    (far : q*s ≤ R₁-R₀) (far' : v*s + C*S.errB s*Λ^k ≤ 3*β*(R₁-R₀))
    (cut : C*Λ^k ≤ δ) (err : C*S.errB (L+1)*Λ^k + F.C + v ≤ e) :
    Local X F.Φ v a s L δ ε e κ (siteWindow y₀ R₀) (siteWindow y₀ R₁) := by
  have hL : 0 < L := hδ.trans_le hδL
  have hs : 0 < s := by linarith
  have hW := h.errW_pos s
  have bound := fun (t : ℝ) (i j : ℤ) (hi : |(i:ℝ)-y₀| ≤ R₁) =>
    allowance_bound (j := j) (h := t) hu hs.le hW hΛ hi
  have pw : ∀ (t : ℝ) (i j : ℤ), |(i:ℝ)-y₀| ≤ R₁ → allowance S s y₀ u t i j ^ k ≤ Λ^k :=
    fun t i j hi => pow_le_pow_left₀ (bound t i j hi).1 (bound t i j hi).2 k
  have hΛ0 : 0 ≤ Λ^k := by
    have l1 := Real.log_nonneg (by linarith : 1 ≤ 2+s)
    have l2 := Real.log_nonneg (by linarith [div_nonneg hR0 hW.le] : 1 ≤ 2 + R₁/S.errW s)
    exact pow_nonneg (by linarith) k
  have mono : ∀ t, t ≤ L+1 → S.errB t ≤ S.errB (L+1) := fun t ht =>
    h.mono (Set.mem_Ioi.2 (h.t₀_pos.trans_le (le_max_left _ _)))
      (Set.mem_Ioi.2 (h.t₀_pos.trans_le (le_max_left _ _))) (max_le_max le_rfl ht)
  have er : ∀ (t : ℝ) (i j : ℤ), t ≤ L+1 → |(i:ℝ)-y₀| ≤ R₁ →
      C*S.errB t*allowance S s y₀ u t i j ^ k ≤ C*S.errB (L+1)*Λ^k := fun t i j ht hi =>
    mul_le_mul (mul_le_mul_of_nonneg_left (mono t ht) hC) (pw t i j hi)
      (pow_nonneg (bound t i j hi).1 k) (mul_nonneg hC (h.errB_pos _).le)
  have hF : 0 ≤ F.C := zero_le_one.trans f.C_ge
  refine ⟨?_, ?_, ?_⟩
  · intro c d x y p h1 h2 hp hx
    obtain ⟨p', hp', -⟩ := widen (v := v) hX hp (.inl rfl) (.inl rfl) h1 h2
    have hx' : |(x:ℝ)-y₀| ≤ R₁ := le_trans hx hR
    have e1 : time (before (a+s)) - time (before a) = s := by
      change a+s-a = s; ring
    have k1 := (hc (before a) (before (a+s)) (.inl rfl) (.inl rfl) le_rfl le_rfl
      (by change a < a+s; linarith) x y).1 p' hp'
    simp only [e1] at k1
    have k2 : p'.cost v ≤ v*s := by
      have hd : p'.duration = s := by
        rw [History.duration, hp'.1.2.1, hp'.1.2.2]; exact e1
      have hn : (0:ℝ) ≤ p'.reward := by exact_mod_cast reward_nonneg hp'.1.1
      rw [History.cost, hd]; linarith
    have k3 : C*S.errB s*allowance S s y₀ u s x y ^ k ≤ C*S.errB s*Λ^k :=
      mul_le_mul_of_nonneg_left (pw _ _ _ hx') (mul_nonneg hC (h.errB_pos _).le)
    have k4 : |(y:ℝ)-x| ≤ R₁-R₀ := by
      rcases le_total (q*s) |(y:ℝ)-x| with hq | hq
      · have k5 := hP.out s _ hs hq
        have k6 := hP.nonneg s ((y:ℝ)-x) hs.le
        have k7 : 3*β*|(y:ℝ)-x| ≤ (1-ε)*F.Φ s ((y:ℝ)-x) := by
          have := mul_pos hβ hs
          nlinarith
        exact le_of_mul_le_mul_left (by linarith : 3*β*|(y:ℝ)-x| ≤ 3*β*(R₁-R₀)) (by positivity)
      · exact hq.trans far
    have hx0 : |(x:ℝ)-y₀| ≤ R₀ := hx
    change |(y:ℝ)-y₀| ≤ R₁
    have := abs_sub_le (y:ℝ) x y₀
    linarith
  · intro c d x y p h1 h2 hl hp hx
    have lc : IsLayer none c := hp.1.2.1 ▸ hp.1.1.1
    have ld : IsLayer none d := hp.1.2.2 ▸ hp.1.1.2.1
    have hcd : c ≤ d := by
      have := hp.1.1.2.2.1; rwa [hp.1.2.1, hp.1.2.2] at this
    have t1 : a ≤ time c := time_mono h1
    have t2 : time d ≤ a+s := time_mono h2
    have t3 := time_mono hcd
    -- a longer piece, by one unit of waiting
    have fin : ∀ b₁ b₂ : Layer, IsLayer none b₁ → IsLayer none b₂ → b₁ ≤ c → d ≤ b₂ →
        a ≤ time b₁ → time b₂ ≤ a+s → time b₂ - time b₁ = time d - time c + 1 →
        (1-ε)*F.Φ (time d - time c) ((y:ℝ)-x) - e ≤ p.cost v := by
      intro b₁ b₂ l₁ l₂ g1 g2 g3 g4 g5
      obtain ⟨p', hp', hcost⟩ := widen (v := v) hX hp l₁ l₂ g1 g2
      have k1 := (hc b₁ b₂ l₁ l₂ g3 g4 (by linarith) x y).1 p' hp'
      simp only [g5] at k1 hcost
      have k2 := er (time d - time c + 1) x y (by linarith) hx
      have k3 := (abs_le.1 (f.lipschitz (time d - time c) (time d - time c + 1)
        ((y:ℝ)-x) ((y:ℝ)-x) (by linarith) (by linarith))).2
      rw [sub_self, abs_zero, add_zero, show time d - time c - (time d - time c + 1) = -1 by ring,
        abs_neg, abs_one, mul_one] at k3
      nlinarith
    by_cases hr : time d + 1 ≤ a+s
    · refine fin c (before (time d + 1)) lc (.inl rfl) le_rfl
        (Prod.Lex.le_iff.2 (.inl ?_)) t1 hr ?_
      · change time d < time d + 1; linarith
      · change time d + 1 - time c = _; ring
    · push Not at hr
      refine fin (before (time c - 1)) d (.inl rfl) ld
        (Prod.Lex.le_iff.2 (.inl ?_)) le_rfl ?_ t2 ?_
      · change time c - 1 < time c; linarith
      · change a ≤ time c - 1; linarith
      · change time d - (time c - 1) = _; ring
  · intro t l x y h1 h2 h3 h4 hx hy
    have hl : 0 < l := hδ.trans_le h3
    have e1 : time (before (t+l)) - time (before t) = l := by
      change t+l-t = l; ring
    have k1 := (hc (before t) (before (t+l)) (.inl rfl) (.inl rfl) h1 h2
      (by change t < t+l; linarith) x y).2
    simp only [e1] at k1
    obtain ⟨p, hp, hcost⟩ := k1 (hy.trans (mul_le_mul_of_nonneg_right hκ hl.le))
      (((mul_le_mul_of_nonneg_left (pw _ _ _ hx) hC).trans cut).trans h3)
    exact ⟨p, hp, by linarith [er l x y (by linarith) hx]⟩

end TetrominoDeposition.Shells.Repeat
