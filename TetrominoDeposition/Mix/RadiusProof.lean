/-
Le Chen. The proof of `UniformGoodRadius`: L:mix-shell-path, L:mix-shell-ends and
L:mix-shell-offers with one polynomial bound L, from the scale, its ratios, E:mix-54 and
L:mix-nesting. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RadiusNumbers
public import TetrominoDeposition.Mix.NestedProof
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

universe v

lemma sq_small {x η : ℝ} (h0 : 0 ≤ x) (h : x ≤ min 1 η) : x ^ 2 ≤ η := by
  have h₁ := h.trans (min_le_left _ _)
  have h₂ := h.trans (min_le_right _ _)
  nlinarith

/-- The largest budget at the lengths from r to W n^P. -/
lemma budget_large {κ Z W P n r s : ℝ} {k : ℕ} (hκ : 0 < κ) (hZ : 1 ≤ Z) (hW : 1 ≤ W) (hn : 1 ≤ n)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ W * n ^ P) (hk : κ * k * P ≤ 1) :
    shellAllowance κ Z r s ^ k ≤ (Z * W ^ κ) ^ k * n := by
  have hn0 : 0 < n := by linarith
  have hnP : 0 < n ^ P := by positivity
  have h0 : 0 < s := by linarith
  have h1 : max (s / r) (r / s) ≤ W * n ^ P := by
    refine max_le ((div_le_self h0.le hr).trans hs) (((div_le_one h0).2 hrs).trans ?_)
    linarith
  have h2 : 0 ≤ max (s / r) (r / s) := le_max_of_le_left (by positivity)
  have h3 : shellAllowance κ Z r s ≤ Z * W ^ κ * n ^ (P * κ) := by
    unfold shellAllowance
    calc _ ≤ Z * (W * n ^ P) ^ κ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h2 h1 hκ.le) (by linarith)
      _ = _ := by rw [Real.mul_rpow (by linarith) hnP.le, ← Real.rpow_mul hn0.le]; ring
  have h4 : 0 ≤ shellAllowance κ Z r s := mul_nonneg (by linarith) (Real.rpow_nonneg h2 _)
  calc _ ≤ (Z * W ^ κ * n ^ (P * κ)) ^ k := pow_le_pow_left₀ h4 h3 k
    _ = (Z * W ^ κ) ^ k * n ^ (P * κ * k) := by rw [mul_pow, ← Real.rpow_mul_natCast hn0.le]
    _ ≤ (Z * W ^ κ) ^ k * n ^ (1:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)
    _ = _ := by rw [Real.rpow_one]

-- One statement with many constants: the choices are made in one proof.
set_option maxHeartbeats 1000000 in
/-- **The three consequences at a good radius**, L:mix-shell-path, L:mix-shell-ends and
L:mix-shell-offers. -/
theorem goodRadius (hscale : UniformScale.{v}) (hratio : UniformPowerRatio.{v})
    (hlines : UniformSupportLines.{v}) (hnest : UniformNesting.{v}) : UniformGoodRadius.{v} := by
  obtain ⟨B₀, C₁, t₁, m, hB₀, hC₁, ht₁, hm, hok⟩ := shape_ok hlines
  obtain ⟨ε₁, t₄, m₁, hε₁, hε₁', ht₄, hm₁, hpow⟩ := nestedPowers hratio hlines hnest
  obtain ⟨_, _, s₅, _, _, hs₅, hsc⟩ := hscale
  obtain ⟨α₀, b, R, t₂, hα₀, _, hb, hR, ht₂, hrat⟩ := hratio
  obtain ⟨γ, t₃, hγ, ht₃, hnest⟩ := hnest
  refine ⟨ε₁, max t₁ (max t₂ (max t₃ (max t₄ s₅))), hε₁, hε₁', ht₁.trans (le_max_left _ _), ?_⟩
  intro t₀ ε rs C G k ht₀ hε hε' hrs₀ hrs hC hG hk ξ P hξ hξP
  obtain ⟨hrs₁, hrs⟩ := max_le_iff.1 hrs
  obtain ⟨hrs₂, hrs⟩ := max_le_iff.1 hrs
  obtain ⟨hrs₃, hrs⟩ := max_le_iff.1 hrs
  obtain ⟨hrs₄, hrs₅⟩ := max_le_iff.1 hrs
  have hrs1 : 1 ≤ rs := ht₁.trans hrs₁
  have hrs0 : 0 < rs := by linarith
  have hε4 : ε < 1 / 4 := lt_of_le_of_lt hε' hε₁'
  have hP : 0 < P := hξ.trans hξP
  have hν : 0 < 1 - 2 * b := by linarith
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨κ₁, hκ₁, hnest⟩ := hnest t₀ ε rs C G k ht₀ hε hε4 hrs₀ hrs₃ hC hG hk ξ P hξ hξP
  obtain ⟨κ₂, hκ₂, hpow⟩ := hpow t₀ ε rs C G k ht₀ hε hε' hrs₀ hrs₄ hC hG hk ξ P hξ hξP
  let q : ℕ := k * (m + m₁ + 1)
  have hq : 0 < q := Nat.mul_pos hk (by omega)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hkq : (k:ℝ) ≤ q := by exact_mod_cast Nat.le_mul_of_pos_right k (by omega)
  refine ⟨min κ₁ (min κ₂ (min (α₀ / (2 * q)) (1 / (k * P)))), by positivity, ?_⟩
  intro κ Z T gap hκ hκ' hZ hT hgap
  obtain ⟨hκa, hκ'⟩ := le_min_iff.1 hκ'
  obtain ⟨hκb, hκ'⟩ := le_min_iff.1 hκ'
  obtain ⟨hκc, hκd⟩ := le_min_iff.1 hκ'
  have hκq : κ * (q:ℝ) < α₀ := by
    rw [le_div_iff₀ (by positivity)] at hκc
    linarith
  have hκk : κ * k < α₀ := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hkq hκ.le) hκq
  have hκP : κ * k * P ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hκd
    linarith
  let W := 3 * T + 1 / gap
  have hg1 : 0 < 1 / gap := by positivity
  have hW3 : 3 * T ≤ W := by simp only [W]; linarith
  have hWg : 1 / gap ≤ W := by simp only [W]; linarith
  have hW2 : 2 ≤ W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 ≤ W := by linarith
  obtain ⟨M, f, hM, hf, hnest⟩ := hnest κ W hκ hκa hW1
  obtain ⟨M₂, g₂, hM₂, hpow⟩ := hpow κ W hκ hκb hW1
  obtain ⟨D, hD, hlog⟩ := range_log hM hf (one_le_mul_of_one_le_of_one_le hC₁ hW1) hκ m k
  have hZ0 : 0 ≤ Z := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hC0 : 0 ≤ C₁ := by linarith
  let F₀ : ℝ → ℝ := fun K => freeRange M f C₁ W D k K
  let K₁ : ℝ → ℝ := fun K => K + 2 * K * W + 2 * F₀ K
  let B₁ : ℝ → ℝ := fun K => M₂ * (1 + K₁ K) ^ g₂
  let U₃ : ℝ → ℝ := fun K => freeCost Z T κ (B₁ K) m₁ k
  have pF : Poly₂ fun K _ => F₀ K := Poly₂.free hM hf hC0 hW0 (by linarith)
  have pK : Poly₂ fun K _ => K₁ K :=
    (Poly₂.fst.add (((Poly₂.const two_pos.le).mul Poly₂.fst).mul (Poly₂.const hW0))).add
      ((Poly₂.const two_pos.le).mul pF)
  have pB : Poly₂ fun K _ => B₁ K :=
    (Poly₂.const (by linarith)).mul (((Poly₂.const zero_le_one).add pK).pow g₂)
  have pU : Poly₂ fun K _ => U₃ K :=
    (pB.mul (Poly₂.const (show 0 ≤ (Z * (2 * T) ^ κ) ^ (k * m₁) by positivity))).mul
      (Poly₂.const (show 0 ≤ 2 * T by positivity))
  have p₁ : Poly₂ fun K B => range M f γ W Z k K B :=
    Poly₂.rng hM hZ0 hf hW0 Poly₂.fst Poly₂.snd
  have p₂ : Poly₂ fun K B => pieceCost M f γ W Z k K B :=
    Poly₂.pc hM hZ0 hf hW0 Poly₂.fst Poly₂.snd
  have p₃ : Poly₂ fun K _ => lowCost M Z k K * W ^ γ :=
    (Poly₂.low hM hZ0 Poly₂.fst).mul (Poly₂.const (by positivity))
  have p₄ : Poly₂ fun K _ => linkCost C₁ W M Z m k K := Poly₂.link hC0 hW0 hM0 hZ0
  have p₅ : Poly₂ fun K _ => range M f γ W Z k K (U₃ K) :=
    Poly₂.rng hM hZ0 hf hW0 Poly₂.fst pU
  have p₆ : Poly₂ fun K _ => pieceCost M f γ W Z k K (U₃ K) :=
    Poly₂.pc hM hZ0 hf hW0 Poly₂.fst pU
  obtain ⟨-, M', g, hM', hpoly⟩ := ((((p₁.add p₂).add p₃).add p₄).add p₅).add p₆
  refine ⟨M', g, hM', fun K B hK hB => ?_⟩
  intro L η hη
  have hK0 : 0 ≤ K := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hL : range M f γ W Z k K B + pieceCost M f γ W Z k K B + lowCost M Z k K * W ^ γ +
      linkCost C₁ W M Z m k K + range M f γ W Z k K (U₃ K) + pieceCost M f γ W Z k K (U₃ K) ≤ L :=
    hpoly K B hK hB
  have q₁ := p₁.1 K B hK hB
  have q₂ := p₂.1 K B hK hB
  have q₃ := p₃.1 K B hK hB
  have q₄ := p₄.1 K B hK hB
  have q₅ := p₅.1 K B hK hB
  have q₆ := p₆.1 K B hK hB
  have q₇ := pF.1 K B hK hB
  have q₈ := p₂.1 K 1 hK le_rfl
  have hKW0 : 0 ≤ 2 * K * W := by positivity
  have hKK : K ≤ K₁ K := by simp only [K₁]; linarith only [hKW0, q₇]
  have hKW : 2 * K * W ≤ K₁ K := by simp only [K₁]; linarith only [hK0, q₇]
  have hKF : 2 * F₀ K ≤ K₁ K := by simp only [K₁]; linarith only [hK0, hKW0]
  have hB₁ : 1 ≤ B₁ K := one_le_mul_of_one_le_of_one_le hM₂ (one_le_pow₀ (by linarith))
  let H := range M f γ W Z k K (linkCost C₁ W M Z m k K)
  have hH0 : 0 ≤ H := (Poly₂.rng (γ := γ) (k := k) hM hZ0 hf hW0 Poly₂.fst p₄).1 K B hK hB
  -- the length of the pieces at the two ends
  obtain ⟨τ, hτ, hτ1, hτs⟩ := (end_small (W := W) (m := m) hκ hZ hC0 hW0 hM0
    (zero_le_one.trans hB₁) hH0 (by linarith : (0:ℝ) ≤ R) hκq (half_pos hη)).and
      (small_lt (half_pos hgap))
  obtain ⟨hτe, hτg⟩ := hτs τ hτ le_rfl
  -- the time tolerance
  let e := min 1 η
  have he : 0 < e := lt_min one_pos hη
  let l := lowCost M Z k K
  obtain ⟨δ, hδ, hδ1, hδs⟩ := (small_pow hα₀ (2 * R) he).and
    ((small_pow hα₀ (C₁ * (4 * pieceCost M f γ W Z k K B) * R) hη).and
    ((small_pow hα₀ (C₁ * (4 * pieceCost M f γ W Z k K (U₃ K)) * R) hη).and
    ((small_pow hα₀ (C₁ * (4 * pieceCost M f γ W Z k K 1) * (2 * R)) hη).and
    ((small_pow hγ l hη).and ((small_pow hγ (l * 2 ^ γ) hη).and
    ((return_small (W := W) hκ hZ hC0 hW0 hM0 hK0 (by linarith : (0:ℝ) ≤ R) hκk he).and
      (small_lt (show 0 < τ / 4 by positivity))))))))
  -- the scale and the field at large sizes
  have slow : ∀ Q : ℝ, 0 ≤ Q → ∃ n₀ : ℝ, 2 ≤ n₀ ∧ ∀ (S : Type v) [MeasurableSpace S]
      (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A → ∀ n s : ℝ, n₀ ≤ n → rs ≤ n ^ (ξ / 2) →
        n ^ (ξ / 2) ≤ s → B₀ * (Q * (A s ^ 2 / s)) < A rs ^ 2 / rs := fun Q hQ => by
    obtain ⟨n₀, hn₀, h⟩ := large_slow hξ hν hrs0 (B₀ * Q * R ^ 2)
    refine ⟨n₀, hn₀, fun S _ X A hA n s hn h₁ h₂ => ?_⟩
    have hs := h₁.trans h₂
    have hr' : Ratios X b R t₂ := fun r t A B h₁ h₂ h₃ h₄ => (hrat S X r t A B h₁ h₂ h₃ h₄).2
    have hv := velocity_le hr' hrs₂ hrs0 hs (hA rs hrs₀) (hA s (hrs₀.trans hs))
    have hqs : 0 < A rs ^ 2 / rs := by
      have : 0 < A rs := lt_of_lt_of_le one_pos (hA rs hrs₀).1
      positivity
    calc _ ≤ B₀ * (Q * (A rs ^ 2 / rs * (R ^ 2 * (rs / s) ^ (1 - 2 * b)))) := by gcongr
      _ = A rs ^ 2 / rs * (B₀ * Q * R ^ 2 * (rs / s) ^ (1 - 2 * b)) := by ring
      _ < A rs ^ 2 / rs * 1 := mul_lt_mul_of_pos_left (h n s hn h₂) hqs
      _ = _ := mul_one _
  obtain ⟨n₁, hn₁, hnest⟩ := hnest Z (P + 2) hZ (by linarith)
  obtain ⟨n₂, hn₂, hlarge⟩ := large_power hξ rs
  obtain ⟨n₃, hn₃, hwidth⟩ := slow 1 zero_le_one
  have field : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ),
      ScaleFrom X t₀ A → ∀ lam : ℝ, Supports X (A rs ^ 2 / rs) lam → ∀ (Y : AxisZ) (n r : ℝ),
        n₁ ≤ n → n₂ ≤ n → n₃ ≤ n → n ^ ξ ≤ r → r ≤ n ^ P →
          GoodField X A t₀ (A rs ^ 2 / rs) lam ε C G k κ Z r Y →
            Field X Y A (A rs ^ 2 / rs) lam ε M f γ W r (n ^ (ξ / 2)) (W * n ^ P) (n ^ (P + 2)) κ Z
              B₀ C₁ t₁ α₀ R m k := by
    intro S _ X A hA lam hlam Y n r h₁ h₂ h₃ hr hr' hY
    obtain ⟨hreg, hclear, hshell⟩ := hY
    have hn1 : 1 ≤ n := by linarith
    have hs := hlarge n h₂
    have hξξ : n ^ (ξ / 2) ≤ n ^ ξ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact
      { bound := fun s hs hs' =>
          hnest S X A hA lam hlam Y hreg hclear n r s h₁ hr hr' hs hs' hshell
        scale := fun s h => hA s (hrs₀.trans (hs.trans h))
        ratio := fun s t h h' => by
          have hs₀ := hs.trans h
          have := hrat S X s t _ _ (hrs₂.trans hs₀) h' (hA s (hrs₀.trans hs₀))
            (hA t (hrs₀.trans (hs₀.trans h')))
          exact ⟨this.1, this.2.2⟩
        width := fun s h => by simpa only [one_mul] using hwidth S X A hA n s h₃ hs h
        shape := hok S X rs (A rs) lam hrs₁ (hA rs hrs₀) hlam
        cut := (cuttingPlanarity Y hreg).1
        t₁_one := ht₁
        s₀_ge := hrs₁.trans hs
        r_ge := hξξ.trans hr
        r_le := hr'.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hW1)
        eps := hε
        eps_le := hε4.le
        M_one := hM
        f_pos := hf
        γ_pos := hγ
        W_two := hW2
        κ_pos := hκ
        Z_one := hZ
        B₀_two := hB₀
        C_one := hC₁
        R_one := hR
        α₀_pos := hα₀ }
  -- a multiple of r is at least the smallest length
  have hsmall : ∀ {c n r : ℝ}, 0 < c → 1 ≤ n → 1 / c ≤ n ^ (ξ / 2) → n ^ ξ ≤ r →
      n ^ (ξ / 2) ≤ c * r := fun {c n r} hc hn h hr => by
    have h0 : 0 < n ^ (ξ / 2) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : n ^ ξ = n ^ (ξ / 2) * n ^ (ξ / 2) := by
      rw [← Real.rpow_add (by linarith), add_halves]
    have h2 : 1 ≤ c * n ^ (ξ / 2) := by rwa [div_le_iff₀' hc] at h
    calc n ^ (ξ / 2) = 1 * n ^ (ξ / 2) := (one_mul _).symm
      _ ≤ c * n ^ (ξ / 2) * n ^ (ξ / 2) := mul_le_mul_of_nonneg_right h2 h0.le
      _ = c * n ^ ξ := by rw [h1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hc.le
  -- a multiple of A² at the radius is below n^(P+2)
  have hbox : ∀ {c n u : ℝ}, 0 ≤ c → 1 ≤ n → c ≤ n → u ≤ n ^ P → c * u ≤ n ^ (P + 2) :=
    fun {c n u} hc hn h hu => by
      have h0 : 0 < n ^ P := Real.rpow_pos_of_pos (by linarith) _
      calc c * u ≤ c * n ^ P := mul_le_mul_of_nonneg_left hu hc
        _ ≤ n ^ 2 * n ^ P := mul_le_mul_of_nonneg_right (by nlinarith) h0.le
        _ = _ := by rw [Real.rpow_add (by linarith), Real.rpow_two]; ring
  have hA2 : ∀ {S : Type v} [MeasurableSpace S] {X : Diagram S} {A : ℝ → ℝ}, ScaleFrom X t₀ A →
      ∀ {s : ℝ}, rs ≤ s → A s ^ 2 ≤ s := fun {S} _ {X A} hA {s} hs => by
    have h1 := ((hsc S X s (hrs₅.trans hs)).2 (A s) (hA s (hrs₀.trans hs))).2
    have h2 : 0 ≤ A s := by linarith [(hA s (hrs₀.trans hs)).1]
    calc A s ^ 2 ≤ Real.sqrt s ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ = s := Real.sq_sqrt (by linarith)
  have hRδ : ∀ {h : ℝ}, 0 < h → 0 ≤ R * h ^ α₀ := fun {h} hh => by positivity
  refine ⟨δ, hδ, ?_, fun h hh hhδ => ?_⟩
  · obtain ⟨d₁, d₂, d₃, -, d₅, -, -, d₈⟩ := hδs δ hδ le_rfl
    have hsq : (R * δ ^ α₀) ^ 2 ≤ η := sq_small (hRδ hδ) (by linarith [hRδ hδ])
    obtain ⟨n₄, hn₄, hpow⟩ := hpow Z (P + 2) (K₁ K) hZ (by linarith) (hK.trans hKK)
    obtain ⟨n₅, hn₅, hs₁⟩ := slow (2 * K * W) (by positivity)
    obtain ⟨n₆, hn₆, hs₂⟩ := slow ((B₁ K * (Z * (1 / τ) ^ κ) ^ k + 1) * W) (by positivity)
    obtain ⟨n₇, hn₇, hl₁⟩ := large_power hξ (1 / δ)
    obtain ⟨n₈, hn₈, hl₂⟩ := large_power hξ (1 / (τ / 2))
    let c₉ := F₀ K * (Z * W ^ κ) ^ k * W
    refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ (max n₇ (max n₈
      (max (H + 1) c₉)))))))), hn₁.trans (le_max_left _ _), ?_⟩
    intro S _ X A hA qs lam hlam Y n r hn hr hr' hY o
    obtain ⟨m₁', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₂', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₃', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₄', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₅', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₆', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₇', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₈', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₉', hn⟩ := max_le_iff.1 hn
    have F := field S X A hA lam hlam Y n r m₁' m₂' m₃' hr hr' hY
    have hn1 : 1 ≤ n := by linarith
    have hrsn := hlarge n m₂'
    have hr1 : rs ≤ r := hrsn.trans F.r_ge
    have hr0 : 0 < r := by linarith
    have hnP : 0 < n ^ P := Real.rpow_pos_of_pos (by linarith) _
    have hsδ := hsmall hδ hn1 (hl₁ n m₇') hr
    have hsτ := hsmall (half_pos hτ) hn1 (hl₂ n m₈') hr
    have hsτ2 : 2 * n ^ (ξ / 2) ≤ τ * r := by linarith
    have hAr := (hA2 hA hr1).trans hr'
    have nest : NestedAt X Y A W r (n ^ (ξ / 2)) (W * n ^ P) (n ^ (P + 2)) κ Z (K₁ K) (B₁ K) m₁
        k := fun plain o p a b np h₁ h₂ h₃ h₄ =>
      hpow S X A hA lam hlam Y n r m₄' hr hr' hY plain o p a b np h₁ h₂ h₃ h₄
    have hS : W * r ≤ W * n ^ P := mul_le_mul_of_nonneg_left hr' hW0
    refine ⟨?_, ?_, ?_⟩
    · exact F.bounded hK0 hB0 (by linarith) (by linarith) hδ hδ1 hsδ hsq
        ((le_of_eq (by ring)).trans d₂) (by linarith) (by linarith) (by linarith) d₅
    · exact F.connections hB₁ hK0 hKK hKW (by linarith) (by linarith) hWg hgap nest hτ hτ1
        (by linarith) hδ.le (by linarith) hsτ2 hS rfl
        (hbox (by linarith) hn1 m₉' hAr) (hs₁ S X A hA n r m₅' hrsn F.r_ge)
        (hs₂ S X A hA n (τ * r) m₆' hrsn (by linarith [F.one_le le_rfl])) hτe (by linarith)
        (by linarith)
    · intro j site offer hsites p hlo hhi hfirst hlast hcomp hvisit
      obtain ⟨hoff, hstart⟩ := hcomp.offered (rawSpeed X) hsites
      have hα := X.pos
      have h₁ : r ≤ ageBetween X p.first p.last := (div_le_iff₀' hα).1 hlo
      have h₂ : ageBetween X p.first p.last ≤ n ^ P := (le_div_iff₀' hα).1 hhi
      refine F.offered hD hlog hK hKK hKF hT hW3 hB₁ nest (fun s hs hs' => ?_) hδ hδ1 hsδ hsq
        ((le_of_eq (by ring)).trans d₃) (by linarith) (by linarith) hoff h₁
        (h₂.trans (le_mul_of_one_le_left hnP.le hW1)) hfirst hlast ?_ hvisit
      · have h3 := budget_large (k := k) hκ hZ hW1 hn1 (hrs1.trans hr1) hs hs' hκP
        have h4 := (hA2 hA (hr1.trans hs)).trans hs'
        have h5 : 0 ≤ (Z * W ^ κ) ^ k := by positivity
        calc _ ≤ F₀ K * ((Z * W ^ κ) ^ k * n) * (W * n ^ P) := by
              have : 0 ≤ (Z * W ^ κ) ^ k * n := by positivity
              gcongr
          _ = c₉ * (n * n ^ P) := by simp only [c₉]; ring
          _ ≤ n * (n * n ^ P) := mul_le_mul_of_nonneg_right hn (by positivity)
          _ = _ := by rw [Real.rpow_add (by linarith), Real.rpow_two]; ring
      · have h3 : |(p.start:ℝ)| ≤ n ^ P := hstart
        linarith [hbox (c := 1) (u := n ^ P) zero_le_one hn1 hn1 le_rfl]
  · obtain ⟨d₁, -, -, d₄, -, d₆, d₇, -⟩ := hδs h hh hhδ
    obtain ⟨n₄, hn₄, hl₁⟩ := large_power hξ (1 / h)
    refine ⟨max n₁ (max n₂ (max n₃ (max n₄ K))), hn₁.trans (le_max_left _ _), ?_⟩
    intro S _ X A hA qs lam hlam Y n r hn hr hr' hY o
    obtain ⟨m₁', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₂', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₃', hn⟩ := max_le_iff.1 hn
    obtain ⟨m₄', hn⟩ := max_le_iff.1 hn
    have F := field S X A hA lam hlam Y n r m₁' m₂' m₃' hr hr' hY
    have hn1 : 1 ≤ n := by linarith
    have hr1 : rs ≤ r := (hlarge n m₂').trans F.r_ge
    have hAr := (hA2 hA hr1).trans hr'
    refine F.returns hK0 hh (hhδ.trans hδ1) (hsmall hh hn1 (hl₁ n m₄') hr)
      (hbox hK0 hn1 hn hAr) (sq_small (by have := hRδ hh; positivity) (by linarith))
      ((le_of_eq (by ring)).trans d₄) (d₇.trans (min_le_right _ _)) (d₇.trans (min_le_left _ _))
      ((le_of_eq ?_).trans d₆)
    rw [Real.mul_rpow two_pos.le hh.le]
    ring

/-- The supply for `UniformGoodRadius`. -/
theorem goodRadiusSupply : GoodRadiusSupply.{v} := fun h₁ h₂ h₃ h₄ => goodRadius h₁ h₂ h₃ h₄

end TetrominoDeposition.Mix.Radii
