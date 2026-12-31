/-
Le Chen. Proof: one bound for every part of a path at a point where all
tests hold. The two ages are arbitrary, and the price is that of the coarsest level. The
logarithm of the displacement goes into half of the price.
-/
module

public import TetrominoDeposition.Mix.PathLevels
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)

/-- The sum of the levels, for scales with the ratio θ. -/
def levelSum (θ : ℝ) : ℝ := ∑' l : ℕ, (1 + 2 * l) * θ ^ l

lemma level_summable {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    Summable fun l : ℕ => (1 + 2 * (l:ℝ)) * θ ^ l := by
  have h : ‖θ‖ < 1 := by rwa [Real.norm_of_nonneg h0.le]
  have h₁ := summable_geometric_of_norm_lt_one h
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left 2
  exact (h₁.add h₂).congr fun l => by simp only [pow_one]; ring

lemma levelSum_nonneg {θ : ℝ} (h0 : 0 < θ) : 0 ≤ levelSum θ :=
  tsum_nonneg fun _ => by positivity

/-- The constant of the bound for one part. -/
def partBound (H θ : ℝ) : ℝ :=
  4 * H * levelSum θ * (1 + Real.log (16 * (4 * H * levelSum θ) + 1))

lemma partBound_nonneg {H θ : ℝ} (hH : 0 ≤ H) (h0 : 0 < θ) : 0 ≤ partBound H θ := by
  have := levelSum_nonneg h0
  have : 0 ≤ Real.log (16 * (4 * H * levelSum θ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  unfold partBound
  positivity

/-- The logarithm of a displacement v is paid by v/16 and a constant. -/
lemma log_absorb {M ρ v : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) :
    M * Real.log (3 + (ρ + v)) ≤ M * Real.log (3 + ρ) + M * Real.log (16 * M + 1) + v / 16 := by
  have hs : 0 < 16 * M + 1 := by positivity
  have h₁ : Real.log (3 + (ρ + v)) ≤ Real.log (3 + ρ) + Real.log (1 + v) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h₂ : Real.log (1 + v) ≤ Real.log (16 * M + 1) + v / (16 * M + 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (1 + v) / (16 * M + 1) by positivity)
    rw [Real.log_div (by positivity) hs.ne'] at h
    have : (1 + v) / (16 * M + 1) ≤ 1 + v / (16 * M + 1) := by
      rw [add_div]
      gcongr
      exact (div_le_one hs).2 (by linarith)
    linarith
  have h₃ : M * (v / (16 * M + 1)) ≤ v / 16 := by
    rw [mul_div_assoc', div_le_div_iff₀ hs (by norm_num)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_right h₂ _)) hM]

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

namespace Tests

variable {ω : S} {e t z n H W θ : ℝ} {J : ℕ} {A : ℕ → ℝ}

/-- The sum over the levels for a path between two arbitrary ages. -/
lemma sum_path (T : Tests X ω e t z n H W θ J A) {i : ℕ} (hi : i ≤ J) {s r : ℝ} (hs : 0 ≤ s)
    (hsr : s ≤ r) (hr : r ≤ t) (hl : r - s ≤ 2 * (t / 2 ^ i)) {cs : List ℤ} {x y q : ℤ}
    (h : runs X ω (e + s) (e + r) cs x y q) : ∃ V : ℝ, |(x:ℝ) - y| ≤ V ∧
      gain X (r - s) q + V / (4 * A i) ≤ levels n (H + W) A (|(y:ℝ) - z| + V) i J := by
  have hH := T.factor
  have hW := T.inner
  have hAJ := T.one_le J le_rfl
  have hAi := T.one_le i hi
  have hu : 0 < t / 2 ^ J := div_pos T.length (by positivity)
  have hnon : ∀ (c v : ℝ), 0 ≤ c → 0 ≤ v → 0 ≤ levels n c A v i J := fun c v hc hv =>
    Finset.sum_nonneg fun l hl' => by
      have := one_pos.trans_le (T.one_le l (Finset.mem_Icc.1 hl').2)
      have := load_nonneg (B := A 0) T.level hv l
      positivity
  have hadd : ∀ v, levels n (H + W) A v i J = levels n H A v i J + levels n W A v i J := fun v => by
    unfold levels
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hlast : ∀ v, 0 ≤ v → 2 * W * load n (A 0) v J ≤ levels n W A v i J := fun v hv => by
    have h₀ := load_nonneg (B := A 0) T.level hv J
    refine (le_mul_of_one_le_right (by positivity) hAJ).trans
      (Finset.single_le_sum (f := fun l => 2 * W * load n (A 0) v l * A l) (fun l hl' => ?_)
        (Finset.mem_Icc.2 ⟨hi, le_rfl⟩))
    have := one_pos.trans_le (T.one_le l (Finset.mem_Icc.1 hl').2)
    have := load_nonneg (B := A 0) T.level hv l
    positivity
  -- the last age of the finest grid
  have hr0 := hs.trans hsr
  set m := ⌊r / (t / 2 ^ J)⌋₊ with hm
  have hm₁ : m * (t / 2 ^ J) ≤ r := (le_div_iff₀ hu).1 (Nat.floor_le (by positivity))
  have hm₂ : r < (m + 1) * (t / 2 ^ J) := (div_lt_iff₀ hu).1 (Nat.lt_floor_add_one _)
  have ht : ((2 ^ J : ℕ):ℝ) * (t / 2 ^ J) = t := by push_cast; field_simp
  have hmJ : m ≤ 2 ^ J := by
    have : (m:ℝ) ≤ ((2 ^ J : ℕ):ℝ) := le_of_mul_le_mul_right (by rw [ht]; linarith) hu
    exact_mod_cast this
  rcases hm₁.eq_or_lt with he | hlt
  · rw [← he] at h hsr hl ⊢
    obtain ⟨V, hV, hb⟩ := T.sum_levels hi J hi le_rfl m hmJ s hs hsr hl cs x y q h
    have hv : 0 ≤ |(y:ℝ) - z| + V := add_nonneg (abs_nonneg _) ((abs_nonneg _).trans hV)
    exact ⟨V, hV, by rw [hadd]; linarith [hnon W _ hW hv]⟩
  have hmlt : m < 2 ^ J := by
    refine lt_of_le_of_ne hmJ fun hE => ?_
    rw [hE, ht] at hlt
    exact hlt.not_ge hr
  -- the piece in the last cell
  have hcell : ∀ {a : ℝ} {l : List ℤ} {w p : ℤ}, m * (t / 2 ^ J) ≤ a → a ≤ r →
      runs X ω (e + a) (e + r) l w y p →
        gain X (r - a) p + |(w:ℝ) - y| / (4 * A i) ≤ 2 * W * load n (A 0) |(y:ℝ) - z| J := by
    intro a l w p ha har hp
    obtain ⟨h₁, h₂⟩ := T.short m hmlt a r ha har hm₂.le l w y p hp
    have h₃ : |(w:ℝ) - y| / (4 * A i) ≤ |(w:ℝ) - y| :=
      div_le_self (abs_nonneg _) (by linarith)
    have h₄ := mul_le_mul_of_nonneg_left (T.height_le le_rfl y) hW
    linarith
  by_cases hms : m * (t / 2 ^ J) ≤ s
  · refine ⟨_, le_rfl, ?_⟩
    have h₁ := hcell hms hsr h
    have hv : 0 ≤ |(y:ℝ) - z| + |(x:ℝ) - y| := by positivity
    have h₂ := mul_le_mul_of_nonneg_left (load_mono (n := n) (B := A 0) (abs_nonneg ((y:ℝ) - z))
      (le_add_of_nonneg_right (abs_nonneg ((x:ℝ) - y))) J) (show 0 ≤ 2 * W by positivity)
    rw [hadd]
    linarith [hnon H _ hH hv, hlast _ hv]
  · push Not at hms
    obtain ⟨w, l, r', p, d, h₁, h₂, -, rfl⟩ :=
      runs_cut X (c := e + m * (t / 2 ^ J)) (by linarith) (by linarith) h
    obtain ⟨V, hV, hb⟩ := T.sum_levels hi J hi le_rfl m hmJ s hs hms.le (by linarith) r' x w p h₂
    have g₁ := hcell le_rfl hm₁ h₁
    have hV0 := (abs_nonneg _).trans hV
    have hw := abs_nonneg ((w:ℝ) - y)
    have hy := abs_nonneg ((y:ℝ) - z)
    refine ⟨|(w:ℝ) - y| + V, by linarith [abs_sub_le (x:ℝ) w y], ?_⟩
    have l₁ := mul_le_mul_of_nonneg_left (load_mono (n := n) (B := A 0) hy
      (show |(y:ℝ) - z| ≤ |(y:ℝ) - z| + (|(w:ℝ) - y| + V) by linarith) J)
      (show 0 ≤ 2 * W by positivity)
    have l₂ := T.levels_mono (i := i) (w := |(y:ℝ) - z| + (|(w:ℝ) - y| + V))
      (add_nonneg (abs_nonneg ((w:ℝ) - z)) hV0) (by linarith [abs_sub_le (w:ℝ) y z]) le_rfl
    have hg : gain X (r - s) (p + d) =
        gain X (m * (t / 2 ^ J) - s) p + gain X (r - m * (t / 2 ^ J)) d := by
      rw [← gain_add]
      congr 1
      ring
    rw [hadd, hg, add_div]
    linarith [hlast (|(y:ℝ) - z| + (|(w:ℝ) - y| + V)) (by positivity)]

lemma levels_le (T : Tests X ω e t z n H W θ J A) {G v : ℝ} (hG : 0 ≤ G) (hv : 0 ≤ v) (i : ℕ) :
    levels n G A v i J ≤
      4 * G * levelSum θ * (n + 1 + Real.log (3 + v / A 0 ^ 2)) * A 0 := by
  have hB := one_pos.trans_le (T.one_le 0 (Nat.zero_le _))
  have hn := T.level
  have hθ := T.ratio.1
  have hL : 0 ≤ Real.log (3 + v / A 0 ^ 2) :=
    Real.log_nonneg (by linarith [div_nonneg hv (sq_nonneg (A 0))])
  calc levels n G A v i J ≤ ∑ l ∈ Finset.Icc i J,
        4 * G * (n + 1 + Real.log (3 + v / A 0 ^ 2)) * A 0 * ((1 + 2 * l) * θ ^ l) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have h₁ := T.upper 0 l (Nat.zero_le _) (Finset.mem_Icc.1 hl).2
        rw [Nat.sub_zero] at h₁
        have h₂ : load n (A 0) v l ≤ (n + 1 + Real.log (3 + v / A 0 ^ 2)) * (1 + 2 * l) := by
          unfold load
          nlinarith [mul_nonneg (add_nonneg hn hL) (Nat.cast_nonneg (α := ℝ) l)]
        have h₃ := load_nonneg (B := A 0) hn hv l
        have h₄ := one_pos.trans_le (T.one_le l (Finset.mem_Icc.1 hl).2)
        calc 2 * G * load n (A 0) v l * A l ≤
            2 * G * ((n + 1 + Real.log (3 + v / A 0 ^ 2)) * (1 + 2 * l)) *
              (2 * θ ^ l * A 0) := by gcongr
          _ = _ := by ring
    _ ≤ 4 * G * (n + 1 + Real.log (3 + v / A 0 ^ 2)) * A 0 * levelSum θ := by
        rw [← Finset.mul_sum]
        gcongr
        exact (level_summable hθ T.ratio.2).sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by ring

/-- **One part of a path.** The two ages are arbitrary. The level i has cells of at least half the
length of the part. -/
theorem part (T : Tests X ω e t z n H W θ J A) {i : ℕ} (hi : i ≤ J) {s r : ℝ} (hs : 0 ≤ s)
    (hsr : s ≤ r) (hr : r ≤ t) (hl : r - s ≤ 2 * (t / 2 ^ i)) {cs : List ℤ} {x y q : ℤ}
    (h : runs X ω (e + s) (e + r) cs x y q) :
    gain X (r - s) q + |(x:ℝ) - y| / (8 * A i) ≤
      partBound (H + W) θ * (n + 1 + Real.log (3 + |(y:ℝ) - z| / A 0 ^ 2)) * A 0 := by
  obtain ⟨V, hV, hb⟩ := T.sum_path hi hs hsr hr hl h
  have hG : 0 ≤ H + W := add_nonneg T.factor T.inner
  have hV0 := (abs_nonneg _).trans hV
  have hA := one_pos.trans_le (T.one_le i hi)
  have hB := one_pos.trans_le (T.one_le 0 (Nat.zero_le _))
  have hn := T.level
  have h₁ := T.levels_le hG (v := |(y:ℝ) - z| + V) (by positivity) i
  have hM : 0 ≤ 4 * (H + W) * levelSum θ :=
    mul_nonneg (by positivity) (levelSum_nonneg T.ratio.1)
  set M := 4 * (H + W) * levelSum θ with hMd
  have h₂ := log_absorb hM (ρ := |(y:ℝ) - z| / A 0 ^ 2) (v := V / A 0 ^ 2) (by positivity)
    (by positivity)
  have hρ : 0 ≤ Real.log (3 + |(y:ℝ) - z| / A 0 ^ 2) :=
    Real.log_nonneg (by linarith [show 0 ≤ |(y:ℝ) - z| / A 0 ^ 2 by positivity])
  have hK : 0 ≤ Real.log (16 * M + 1) := Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  -- the price of the coarsest level is at least 1/(16 A 0) after half of it is kept
  have hup : A i ≤ 2 * A 0 := by
    have h := T.upper 0 i (Nat.zero_le _) hi
    have : θ ^ (i - 0) ≤ 1 := pow_le_one₀ T.ratio.1.le T.ratio.2.le
    nlinarith
  have h₃ : V / A 0 ^ 2 / 16 * A 0 ≤ V / (8 * A i) := by
    rw [show V / A 0 ^ 2 / 16 * A 0 = V / (8 * (2 * A 0)) by field_simp; ring]
    exact div_le_div_of_nonneg_left hV0 (by positivity) (by linarith)
  have h₄ : V / (4 * A i) = V / (8 * A i) + V / (8 * A i) := by field_simp; ring
  have h₅ : |(x:ℝ) - y| / (8 * A i) ≤ V / (8 * A i) := by gcongr
  rw [add_div] at h₁
  have h₆ := mul_le_mul_of_nonneg_right h₂ hB.le
  have h₇ : 0 ≤ M * Real.log (16 * M + 1) * (n + Real.log (3 + |(y:ℝ) - z| / A 0 ^ 2)) * A 0 := by
    positivity
  have h₈ : partBound (H + W) θ = M * (1 + Real.log (16 * M + 1)) := rfl
  rw [h₈]
  nlinarith

end Tests

end TetrominoDeposition.Mix.PathMotion
