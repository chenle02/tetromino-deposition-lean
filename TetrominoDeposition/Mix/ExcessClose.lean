/-
Le Chen. Proof: L:mix-n-39. All constants come before the space and the
fraction. The normalized means at one slope grow by at most 1 + C in all, so one step of the
sequence of ages has a small growth at each of the m + 1 quarterings. Book, Chapter 19. The
inputs are the scale (F7), E:mix-9, L:mix-a7 and E:mix-41. L:mix-n-41 is not used.
-/
module

public import TetrominoDeposition.Mix.RatioSupplyTarget
public import TetrominoDeposition.Mix.ExcessAges
public import TetrominoDeposition.Mix.ExcessJoin
import TetrominoDeposition.Mix.ExcessGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Excess

open Graphical Cell
open Ages (Diagram)
open PathBins (PieceBound piece_bound)

universe v

/-- One step serves for all l at once. -/
lemma common_step {ν : ℕ → ℕ → ℝ} {m N : ℕ} {C κ : ℝ} (hN : 1 ≤ N)
    (hup : ∀ l ≤ m, ν l N ≤ 1) (hlo : ∀ l ≤ m, -C ≤ ν l 0)
    (hinc : ∀ l ≤ m, ∀ j < N, 0 ≤ ν l (j+1) - ν l j)
    (hsmall : (m + 1) * (1 + C) ≤ N * κ) :
    ∃ j < N, ∀ l ≤ m, ν l (j+1) - ν l j ≤ κ := by
  have hs : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range (m+1), (ν l (j+1) - ν l j) ≤
      ∑ _j ∈ Finset.range N, κ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _l ∈ Finset.range (m+1), (1 + C) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl' : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          rw [Finset.sum_range_sub (ν l)]
          linarith [hup l hl', hlo l hl']
      _ = (m + 1) * (1 + C) := by simp [mul_add]
      _ ≤ N * κ := hsmall
      _ = _ := by simp
  obtain ⟨j, hj, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega)) hs
  refine ⟨j, Finset.mem_range.1 hj, fun l hl => ?_⟩
  refine (Finset.single_le_sum (f := fun l => ν l (j+1) - ν l j) (fun i hi => ?_)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans h
  exact hinc i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j (Finset.mem_range.1 hj)

/-- The age T: at all its quarterings the overrun at one slope is small. The ages run from H s to
4^m H k^N s. -/
theorem pick_age {S : Type*} [MeasurableSpace S] {X : Diagram S} {δ C p u H s Δ : ℝ} {k m N : ℕ}
    (hu : 0 < u) (hC : 0 < C) (hH : 0 < H * s) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hδ : δ ≤ Δ / 4)
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hkC : C / Real.sqrt k ≤ Δ / 8)
    (hNs : (m + 1) * (1 + C) ≤ N * (Δ / 8))
    (hsc : ∀ t : ℝ, H * s ≤ t → ∃ b, IsScale X t b)
    (hready : ∀ t b : ℝ, H * s ≤ t → t ≤ 4 ^ m * (H * s * (k:ℝ) ^ N) → IsScale X t b →
      Ready X δ C p u t b) :
    ∃ T : ℝ, ∀ l ≤ m, H * s ≤ T / 4 ^ l ∧ T / 4 ^ l ≤ 4 ^ m * (H * s * (k:ℝ) ^ N) ∧
      ∀ b, IsScale X (T / 4 ^ l) b → overrun X u b (T / 4 ^ l) ≤ Δ := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ → ℝ, ∀ l j, τ l j = 4 ^ m * (H * s * (k:ℝ) ^ j) / 4 ^ l :=
    ⟨_, fun _ _ => rfl⟩
  have hlow (l : ℕ) (hl : l ≤ m) (j : ℕ) : H * s ≤ τ l j := by
    have h1 : (4:ℝ) ^ l ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hl
    have h2 : (1:ℝ) ≤ (k:ℝ) ^ j := one_le_pow₀ hk'
    rw [hτ, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul h1 (le_mul_of_one_le_right hH.le h2) hH.le (by positivity)
  have hup (l j : ℕ) (hj : j ≤ N) : τ l j ≤ 4 ^ m * (H * s * (k:ℝ) ^ N) := by
    have h1 : (1:ℝ) ≤ 4 ^ l := one_le_pow₀ (by norm_num)
    have h2 : (k:ℝ) ^ j ≤ (k:ℝ) ^ N := pow_le_pow_right₀ hk' hj
    rw [hτ]
    exact (div_le_self (by positivity) h1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hH.le) (by positivity))
  have hstep (l j : ℕ) : τ l (j+1) = k * τ l j := by rw [hτ, hτ, pow_succ]; ring
  have hpos (l : ℕ) (hl : l ≤ m) (j : ℕ) : 0 < τ l j := hH.trans_le (hlow l hl j)
  have h₃ : 1 ≤ (1 + Δ / 2) * (1 - δ) := by nlinarith
  have hjoin (l : ℕ) (hl : l ≤ m) (j : ℕ) (hj : j < N) (b : ℝ) (hb : IsScale X (τ l (j+1)) b) :
      0 ≤ normMean X u (τ l (j+1)) - normMean X u (τ l j) ∧
        overrun X u b (τ l (j+1)) ≤
          2 * (normMean X u (τ l (j+1)) - normMean X u (τ l j) + C / Real.sqrt k) + Δ / 2 := by
    obtain ⟨a, ha⟩ := hsc _ (hlow l hl j)
    have h₁ := hready _ a (hlow l hl j) (hup l j hj.le) ha
    have h₂ := hready _ b (hlow l hl (j+1)) (hup l (j+1) hj) hb
    refine join_step (hpos l hl j) hu (scale_pos ha) (scale_pos hb) hC hk (hstep l j)
      (half_pos hΔ) (by linarith) h₁.low h₁.mem h₁.square h₂.low ?_
    have hK := mul_pos (hpos l hl (j+1)) (gainAt_pos X hu)
    calc _ ≤ (1 + Δ / 2) * (1 - δ) * (τ l (j+1) * gainAt X u) :=
          le_mul_of_one_le_left hK.le h₃
      _ = (1 + Δ / 2) * ((1 - δ) * (τ l (j+1) * gainAt X u)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂.up (by positivity)
  obtain ⟨j, hj, hgrow⟩ := common_step (ν := fun l j => normMean X u (τ l j)) hN
    (fun l hl => normMean_le X (hpos l hl N) hu)
    (fun l hl => by
      obtain ⟨a, ha⟩ := hsc _ (hlow l hl 0)
      have h₁ := hready _ a (hlow l hl 0) (hup l 0 (Nat.zero_le N)) ha
      exact (norm_moment (hpos l hl 0) hu (scale_pos ha) hC h₁.low h₁.mem h₁.square).2.2)
    (fun l hl j hj => by
      obtain ⟨b, hb⟩ := hsc _ (hlow l hl (j+1))
      exact (hjoin l hl j hj b hb).1) hNs
  refine ⟨4 ^ m * (H * s * (k:ℝ) ^ (j+1)), fun l hl => ?_⟩
  rw [← hτ l (j+1)]
  refine ⟨hlow l hl (j+1), hup l (j+1) hj, fun b hb => ?_⟩
  have h₁ := (hjoin l hl j hj b hb).2
  have h₂ : normMean X u (τ l (j+1)) - normMean X u (τ l j) ≤ Δ / 8 := hgrow l hl
  linarith

/-- **L:mix-n-39.** -/
theorem excessSupply : ExcessSupply.{v} := by
  rintro ⟨_, _, s₀, _, _, hs₀, hscale⟩ ⟨O', hosc⟩ ⟨_, f, G, _, hf, hG, hdisp⟩
    ⟨a₀, c, F, σ, t₀, _, _, hc, hF, hσ, ht₀, hmotion⟩
  intro D M ξ ε L m hD hM hξ hξ' hε hε' hL
  -- the constants
  obtain ⟨g, hg, hge⟩ : ∃ g : ℝ, 1 ≤ g ∧ (PhysicalExcess.gridCount D ξ : ℝ) = g := by
    refine ⟨_, ?_, rfl⟩
    unfold PhysicalExcess.gridCount
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈8 * D / ξ⌉₊]
  obtain ⟨Δ, hΔ, hΔ1, hΔg⟩ : ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 ∧ g * (2 * Δ) = ξ / 2 * ε := by
    have hg0 : 0 < g := by linarith
    refine ⟨ε * ξ / (4 * g), by positivity, ?_, by field_simp; ring⟩
    rw [div_le_one (by positivity)]
    nlinarith
  obtain ⟨O, hO, hO'⟩ : ∃ O : ℝ, 0 < O ∧ O' 1 ≤ O :=
    ⟨max 1 (O' 1), one_pos.trans_le (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨p, hp, hpM, hpO⟩ : ∃ p : ℝ, 1 ≤ p ∧ M ≤ ξ / 4 * p ∧
      O * Real.sqrt (ξ / 4 + 1) ≤ Δ * p := by
    refine ⟨max 1 (max (4 * M / ξ) (O * Real.sqrt (ξ / 4 + 1) / Δ)), le_max_left _ _, ?_, ?_⟩
    · have := (le_max_left _ _).trans (le_max_right 1 (max (4 * M / ξ)
        (O * Real.sqrt (ξ / 4 + 1) / Δ)))
      rw [div_le_iff₀ hξ] at this
      linarith
    · have := (le_max_right _ _).trans (le_max_right 1 (max (4 * M / ξ)
        (O * Real.sqrt (ξ / 4 + 1) / Δ)))
      rw [div_le_iff₀ hΔ] at this
      linarith
  have hR : 0 < pieceRate c := by unfold pieceRate; positivity
  obtain ⟨C, hC, hCe⟩ : ∃ C : ℝ, 0 < C ∧
      squareBound (level c F σ (pieceShare c)) 1 (2 * G) f = C :=
    ⟨_, squareBound_pos (by
      linarith [level_ge hc hF hσ (show 0 < pieceShare c by unfold pieceShare; positivity)]), rfl⟩
  obtain ⟨k, hk1, hkC⟩ : ∃ k : ℕ, 1 ≤ k ∧ C / Real.sqrt k ≤ Δ / 8 := by
    obtain ⟨k, hk⟩ := exists_nat_ge (max 1 ((8 * C / Δ) ^ 2))
    have hk1 : (1:ℝ) ≤ k := (le_max_left _ _).trans hk
    refine ⟨k, by exact_mod_cast hk1, ?_⟩
    have h1 : 8 * C / Δ ≤ Real.sqrt k := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hk)
    rw [div_le_iff₀ hΔ] at h1
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
    linarith
  obtain ⟨N, hN1, hNs⟩ : ∃ N : ℕ, 1 ≤ N ∧ ((m:ℝ) + 1) * (1 + C) ≤ N * (Δ / 8) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (((m:ℝ) + 1) * (1 + C) / (Δ / 8)))
    exact ⟨N, by exact_mod_cast (le_max_left _ _).trans hN,
      (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hN)⟩
  have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hL8 : 8 ≤ 2 * L ^ 2 := by nlinarith
  obtain ⟨H, hH1, hH2, hH3⟩ : ∃ H : ℝ, 2 * L ^ 2 ≤ H ∧ 2 * p ^ 2 ≤ H ∧
      (pieceRate c + 1) * p ^ 2 ≤ H :=
    ⟨max (2 * L ^ 2) (max (2 * p ^ 2) ((pieceRate c + 1) * p ^ 2)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hH0 : 0 < H := by linarith
  obtain ⟨W, hHW, hWe⟩ : ∃ W : ℝ, H ≤ W ∧ ∀ s : ℝ, 4 ^ m * (H * s * (k:ℝ) ^ N) = W * s := by
    refine ⟨4 ^ m * (H * (k:ℝ) ^ N), ?_, fun s => by ring⟩
    exact (le_mul_of_one_le_right hH0.le (one_le_pow₀ hk1')).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  have hW0 : 0 < W := hH0.trans_le hHW
  refine ⟨max s₀ t₀, 2 * L ^ 2 * W, min (ε / 2) (Δ / 4), hs₀.trans (le_max_left _ _), ?_,
    by positivity, min_le_left _ _, ?_⟩
  · nlinarith
  intro S _ X δ s A B hδ hδ' hs hA hB hflat
  have hδΔ : δ ≤ Δ / 4 := hδ'.trans (min_le_right _ _)
  have hs1 : 1 ≤ s := (hs₀.trans (le_max_left _ _)).trans hs
  have hs0 : 0 < s := by linarith
  have h : Flat X δ s (2 * L ^ 2 * W * s) A B := ⟨hA, hB, hδ, by linarith, hflat⟩
  have hsc (r : ℝ) (hr : s ≤ r) : ∃ a, IsScale X r a :=
    (hscale S X r ((le_max_left _ _).trans (hs.trans hr))).1.exists
  have hpiece (r a : ℝ) (hr : s ≤ r) (ha : IsScale X r a) : PieceBound X r a c F σ :=
    piece_bound X (a₀ := a₀) (hs0.le.trans hr)
      (hmotion S X r a ((le_max_right _ _).trans (hs.trans hr)) ha)
  -- the anchor and the slope
  have hHs : s ≤ H * s := le_mul_of_one_le_left hs0.le (by linarith)
  obtain ⟨A₀, hA₀⟩ := hsc (H * s) hHs
  have hu : 0 < p / A₀ := div_pos (by linarith) (scale_pos hA₀)
  have hW2 : W * s ≤ 2 * L ^ 2 * W * s := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hready (t b : ℝ) (ht : H * s ≤ t) (ht' : t ≤ W * s) (hb : IsScale X t b) :
      Ready X δ C p (p / A₀) t b := by
    have h₁ := ready_at h hc hF hσ hf hG hp hsc hpiece
      ((hdisp S X t b (hs1.trans (hHs.trans ht)) hb).2 t
        (hs0.le.trans (hHs.trans ht)) le_rfl).1 hA₀
      (mul_le_mul_of_nonneg_right hH2 hs0.le) (mul_le_mul_of_nonneg_right hH3 hs0.le) hb ht
      (ht'.trans hW2)
    rwa [hCe] at h₁
  obtain ⟨T, hT⟩ := pick_age (δ := δ) (p := p) hu hC (mul_pos hH0 hs0) hΔ hΔ1 hδΔ hk1 hN1 hkC hNs
    (fun t ht => hsc t (hHs.trans ht)) (fun t b ht ht' => hready t b ht (ht'.trans_eq (hWe s)))
  refine ⟨T, fun l hl => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hT l hl
  rw [hWe s] at h₂
  have hlow : 2 * L ^ 2 * s ≤ T / 4 ^ l := (mul_le_mul_of_nonneg_right hH1 hs0.le).trans h₁
  have hup : T / 4 ^ l ≤ 2 * L ^ 2 * W * s / (2 * L ^ 2) := by
    refine h₂.trans_eq ?_
    rw [mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  have ht0 : 0 ≤ T / 4 ^ l := (mul_pos hH0 hs0).le.trans h₁
  refine ⟨hlow, hup, fun a ha => ⟨fun e z he => ?_, h.slow hL ha hlow hup⟩⟩
  have hr := hready _ a h₁ h₂ ha
  have hprob := excess_prob (D := D) he ht0 ha.1 hu hξ hO
    (hpM.trans (mul_le_mul_of_nonneg_left hr.large (by positivity)))
    (hpO.trans (mul_le_mul_of_nonneg_left hr.large hΔ.le))
    (fun n y hn => by
      have := hosc S X (T / 4 ^ l) ht0 1 n y le_rfl hn
      simp only [pow_one, Nat.cast_one, ← Real.sqrt_eq_rpow] at this
      exact ⟨this.1, this.2.trans
        (mul_le_mul_of_nonneg_right hO' (Real.sqrt_nonneg _))⟩) (h₃ a ha) z
  rw [hge, hΔg] at hprob
  exact le_of_mul_le_mul_left hprob (half_pos hξ)

end TetrominoDeposition.Mix.Excess
