/-
Le Chen. Proof: the sum over the levels on one point where all tests
hold. A path is cut at the last grid age of each level. One number V bounds its displacement
and pays at the coarsest scale. Nothing here is random.
-/
module

public import TetrominoDeposition.Mix.PathGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- All tests hold at the point ω, for the interval (e, e+t] and the scales A j at the ages t/2^j.
The number θ < 1 is the ratio of the scales, H the factor of the tests, and W the factor of the
bound inside one cell of the last level J. -/
structure Tests (ω : S) (e t z n H W θ : ℝ) (J : ℕ) (A : ℕ → ℝ) : Prop where
  good : good (X.N ω)
  start : 0 ≤ e
  length : 0 < t
  level : 0 ≤ n
  factor : 0 ≤ H
  inner : 0 ≤ W
  ratio : 0 < θ ∧ θ < 1
  one_le : ∀ j ≤ J, 1 ≤ A j
  upper : ∀ i j, i ≤ j → j ≤ J → A j ≤ 2 * θ ^ (j - i) * A i
  lower : ∀ j ≤ J, A 0 ^ 2 ≤ 2 ^ j * A j ^ 2
  test : ∀ j ≤ J, ∀ m < 2 ^ j, ∀ k,
    ω ∉ failsAt X H n z (t / 2 ^ j) (A j) (e + (m + 1 : ℕ) * (t / 2 ^ j)) j k
  short : ∀ m : ℕ, m < 2 ^ J → ∀ s r : ℝ, m * (t / 2 ^ J) ≤ s → s ≤ r → r ≤ (m + 1) * (t / 2 ^ J) →
    ∀ (cs : List ℤ) (x y q : ℤ), runs X ω (e + s) (e + r) cs x y q →
      gain X (r - s) q ≤ W * height n J (binOf z (A J ^ 2) y) ∧
        |(x:ℝ) - y| ≤ W * height n J (binOf z (A J ^ 2) y)

/-- The size of the threshold for paths that stay within the distance v of the centre. -/
def load (n B v : ℝ) (i : ℕ) : ℝ := n + 2 * i + Real.log (3 + v / B ^ 2)

lemma load_nonneg {n B v : ℝ} (hn : 0 ≤ n) (hv : 0 ≤ v) (i : ℕ) : 0 ≤ load n B v i := by
  have : 0 ≤ Real.log (3 + v / B ^ 2) :=
    Real.log_nonneg (by linarith [div_nonneg hv (sq_nonneg B)])
  unfold load
  positivity

lemma load_mono {n B v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (i : ℕ) :
    load n B v i ≤ load n B w i := by
  have h : 0 ≤ v / B ^ 2 := by positivity
  have : Real.log (3 + v / B ^ 2) ≤ Real.log (3 + w / B ^ 2) :=
    Real.log_le_log (by linarith) (by gcongr)
  unfold load
  linarith

/-- A path of length zero does not move and has no launch. -/
lemma runs_refl {ω : S} {a : ℝ} {cs : List ℤ} {x y q : ℤ} (h : runs X ω a a cs x y q) :
    x = y ∧ q = 0 := by
  unfold runs at h
  rw [Ioc_self] at h
  cases h with
  | stop _ => exact ⟨rfl, rfl⟩
  | step hu => exact absurd hu (notMem_empty _)

namespace Tests

variable {X} {ω : S} {e t z n H W θ : ℝ} {J : ℕ} {A : ℕ → ℝ}

lemma height_le (T : Tests X ω e t z n H W θ J A) {j : ℕ} (hj : j ≤ J) (y : ℤ) :
    height n j (binOf z (A j ^ 2) y) ≤ load n (A 0) |(y:ℝ) - z| j := by
  have hA := one_pos.trans_le (T.one_le j hj)
  have hB := one_pos.trans_le (T.one_le 0 (Nat.zero_le _))
  have h₁ := binOf_abs (z := z) (pow_pos hA 2) y
  have h2 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have h₂ : |(y:ℝ) - z| / A j ^ 2 ≤ 2 ^ j * (|(y:ℝ) - z| / A 0 ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    calc |(y:ℝ) - z| = |(y:ℝ) - z| / A 0 ^ 2 * A 0 ^ 2 := by field_simp
      _ ≤ |(y:ℝ) - z| / A 0 ^ 2 * (2 ^ j * A j ^ 2) :=
          mul_le_mul_of_nonneg_left (T.lower j hj) (by positivity)
      _ = _ := by ring
  have h₃ : (2:ℝ) + |(binOf z (A j ^ 2) y : ℝ)| ≤ 2 ^ j * (3 + |(y:ℝ) - z| / A 0 ^ 2) := by
    linarith
  have h₄ : Real.log ((2:ℝ) ^ j) ≤ j := by
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h₅ : Real.log (2 + |(binOf z (A j ^ 2) y : ℝ)|) ≤
      j + Real.log (3 + |(y:ℝ) - z| / A 0 ^ 2) := by
    refine (Real.log_le_log (by positivity) h₃).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  unfold height load
  linarith

/-- One piece of the level j that starts at a grid age of this level. -/
lemma piece (T : Tests X ω e t z n H W θ J A) {j m : ℕ} (hj : j ≤ J) (hm : m ≤ 2 ^ j) {s : ℝ}
    (hs : 0 ≤ s) (hsm : s ≤ m * (t / 2 ^ j)) (hl : m * (t / 2 ^ j) - s ≤ t / 2 ^ j)
    {cs : List ℤ} {x y q : ℤ} (h : runs X ω (e + s) (e + m * (t / 2 ^ j)) cs x y q) :
    gain X (m * (t / 2 ^ j) - s) q + |(x:ℝ) - y| / (2 * A j) ≤
      H * load n (A 0) |(y:ℝ) - z| j * A j := by
  have hA := one_pos.trans_le (T.one_le j hj)
  have hL := load_nonneg (B := A 0) T.level (abs_nonneg ((y:ℝ) - z)) j
  have hH := T.factor
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Nat.cast_zero, zero_mul] at *
    obtain rfl : s = 0 := le_antisymm hsm hs
    obtain ⟨rfl, rfl⟩ := runs_refl X h
    simp only [gain, Int.cast_zero, mul_zero, sub_self, zero_mul, abs_zero, zero_div, add_zero]
    positivity
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have ht : 0 < t / 2 ^ j := div_pos T.length (by positivity)
    have hk := T.test j hj k (by omega) (binOf z (A j ^ 2) y)
    have hle : t / 2 ^ j ≤ e + (k + 1 : ℕ) * (t / 2 ^ j) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht.le, T.start]
    refine (gain_le X T.good hk (sub_nonneg.2 hsm) hl hle (mem_bin (pow_pos hA 2) y)
      (cs := cs) (by rwa [show e + ((k + 1 : ℕ):ℝ) * (t / 2 ^ j) -
        (((k + 1 : ℕ):ℝ) * (t / 2 ^ j) - s) = e + s by ring])).trans ?_
    gcongr
    exact T.height_le hj y

/-- The bound of the levels i, ..., j together. -/
def levels (n H : ℝ) (A : ℕ → ℝ) (v : ℝ) (i j : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc i j, 2 * H * load n (A 0) v l * A l

lemma levels_mono (T : Tests X ω e t z n H W θ J A) {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w)
    {i j : ℕ} (hj : j ≤ J) : levels n H A v i j ≤ levels n H A w i j := by
  refine Finset.sum_le_sum fun l hl => ?_
  have := one_pos.trans_le (T.one_le l ((Finset.mem_Icc.1 hl).2.trans hj))
  have hH := T.factor
  gcongr
  exact load_mono hv hvw l

lemma levels_succ {v : ℝ} {i j : ℕ} (hij : i ≤ j + 1) :
    levels n H A v i (j+1) = levels n H A v i j + 2 * H * load n (A 0) v (j+1) * A (j+1) :=
  Finset.sum_Icc_succ_top hij _

/-- The price of a level is at least that of the coarsest one. -/
lemma price (T : Tests X ω e t z n H W θ J A) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) {v : ℝ}
    (hv : 0 ≤ v) : v / (4 * A i) ≤ v / (2 * A j) := by
  have h₁ := one_pos.trans_le (T.one_le j hj)
  have h₂ := one_pos.trans_le (T.one_le i (hij.trans hj))
  have h₃ : θ ^ (j - i) ≤ 1 := pow_le_one₀ T.ratio.1.le T.ratio.2.le
  have h₄ : A j ≤ 2 * A i := (T.upper i j hij hj).trans (by nlinarith)
  exact div_le_div_of_nonneg_left hv (by positivity) (by linarith)

/-- **The sum over the levels.** A path that starts at a grid age of the level j ≥ i and is not
longer than two cells of the level i pays its displacement at the scale A i. -/
lemma sum_levels (T : Tests X ω e t z n H W θ J A) {i : ℕ} (hi : i ≤ J) :
    ∀ j, i ≤ j → j ≤ J → ∀ m : ℕ, m ≤ 2 ^ j → ∀ s : ℝ, 0 ≤ s → s ≤ m * (t / 2 ^ j) →
      m * (t / 2 ^ j) - s ≤ 2 * (t / 2 ^ i) → ∀ (cs : List ℤ) (x y q : ℤ),
        runs X ω (e + s) (e + m * (t / 2 ^ j)) cs x y q → ∃ V : ℝ, |(x:ℝ) - y| ≤ V ∧
          gain X (m * (t / 2 ^ j) - s) q + V / (4 * A i) ≤
            levels n H A (|(y:ℝ) - z| + V) i j := by
  have hH := T.factor
  intro j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro _ m hm s hs hsm hl cs x y q h
    have hA := one_pos.trans_le (T.one_le i hi)
    have ht : 0 < t / 2 ^ i := div_pos T.length (by positivity)
    unfold levels
    simp only [Finset.Icc_self, Finset.sum_singleton]
    by_cases h1 : m * (t / 2 ^ i) - s ≤ t / 2 ^ i
    · refine ⟨_, le_rfl, ?_⟩
      have h₁ := T.piece hi hm hs hsm h1 h
      have h₂ := T.price le_rfl hi (abs_nonneg ((x:ℝ) - y))
      have h₃ : load n (A 0) |(y:ℝ) - z| i ≤ load n (A 0) (|(y:ℝ) - z| + |(x:ℝ) - y|) i :=
        load_mono (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) i
      have h₄ := load_nonneg (B := A 0) T.level (abs_nonneg ((y:ℝ) - z)) i
      have h₅ : H * load n (A 0) |(y:ℝ) - z| i * A i ≤
          H * load n (A 0) (|(y:ℝ) - z| + |(x:ℝ) - y|) i * A i := by gcongr
      have h₆ : 0 ≤ H * load n (A 0) |(y:ℝ) - z| i * A i := by positivity
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
        rcases Nat.eq_zero_or_pos m with rfl | h0
        · exact absurd (by simp only [Nat.cast_zero, zero_mul]; linarith) h1
        · exact ⟨m - 1, by omega⟩
      have hk : ((k + 1 : ℕ):ℝ) * (t / 2 ^ i) = k * (t / 2 ^ i) + t / 2 ^ i := by push_cast; ring
      rw [hk] at h h1 hl ⊢
      obtain ⟨w, l, r, p, d, h₁, h₂, -, rfl⟩ :=
        runs_cut X (c := e + k * (t / 2 ^ i)) (by linarith) (by linarith) h
      have g₁ := T.piece (s := k * (t / 2 ^ i)) hi hm (by positivity) (by rw [hk]; linarith)
        (by rw [hk]; linarith) (by rwa [hk])
      have g₂ := T.piece hi (Nat.le_of_succ_le hm) hs (by linarith) (by linarith) h₂
      rw [hk] at g₁
      refine ⟨|(w:ℝ) - y| + |(x:ℝ) - w|, ?_, ?_⟩
      · linarith [abs_sub_le (x:ℝ) w y]
      have p₁ := T.price le_rfl hi (abs_nonneg ((w:ℝ) - y))
      have p₂ := T.price le_rfl hi (abs_nonneg ((x:ℝ) - w))
      set v := |(y:ℝ) - z| + (|(w:ℝ) - y| + |(x:ℝ) - w|) with hv
      have w₁ := abs_nonneg ((w:ℝ) - y)
      have w₂ := abs_nonneg ((x:ℝ) - w)
      have w₃ := abs_sub_le (w:ℝ) y z
      have l₁ : H * load n (A 0) |(y:ℝ) - z| i * A i ≤ H * load n (A 0) v i * A i := by
        gcongr
        exact load_mono (abs_nonneg _) (by linarith) i
      have l₂ : H * load n (A 0) |(w:ℝ) - z| i * A i ≤ H * load n (A 0) v i * A i := by
        gcongr
        exact load_mono (abs_nonneg _) (by linarith) i
      have hg : gain X (k * (t / 2 ^ i) + t / 2 ^ i - s) (p + d) =
          gain X (k * (t / 2 ^ i) - s) p +
            gain X (k * (t / 2 ^ i) + t / 2 ^ i - k * (t / 2 ^ i)) d := by
        rw [← gain_add]
        congr 1
        ring
      rw [hg, add_div]
      linarith
  | succ j hij ih =>
    intro hj m hm s hs hsm hl cs x y q h
    have hjJ : j ≤ J := Nat.le_of_succ_le hj
    have hA := one_pos.trans_le (T.one_le (j+1) hj)
    have hc : t / 2 ^ j = 2 * (t / 2 ^ (j+1)) := by rw [pow_succ]; field_simp
    have ht : 0 < t / 2 ^ (j+1) := div_pos T.length (by positivity)
    have hpow : 2 ^ (j+1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    have hlast : ∀ v : ℝ, 0 ≤ v → 0 ≤ 2 * H * load n (A 0) v (j+1) * A (j+1) := fun v hv => by
      have := load_nonneg (B := A 0) T.level hv (j+1)
      positivity
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : ((2 * k : ℕ):ℝ) * (t / 2 ^ (j+1)) = k * (t / 2 ^ j) := by rw [hc]; push_cast; ring
      rw [hk] at h hsm hl ⊢
      obtain ⟨V, hV, hb⟩ := ih hjJ k (by omega) s hs hsm hl cs x y q h
      refine ⟨V, hV, hb.trans ?_⟩
      rw [levels_succ (Nat.le_succ_of_le hij)]
      exact le_add_of_nonneg_right
        (hlast _ (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans hV)))
    · have hk : ((2 * k + 1 : ℕ):ℝ) * (t / 2 ^ (j+1)) = k * (t / 2 ^ j) + t / 2 ^ (j+1) := by
        rw [hc]; push_cast; ring
      by_cases hsk : (k:ℝ) * (t / 2 ^ j) ≤ s
      · refine ⟨_, le_rfl, ?_⟩
        have h₁ := T.piece hj hm hs hsm (by rw [hk]; linarith) h
        have h₂ := T.price (Nat.le_succ_of_le hij) hj (abs_nonneg ((x:ℝ) - y))
        have hv : |(y:ℝ) - z| ≤ |(y:ℝ) - z| + |(x:ℝ) - y| :=
          le_add_of_nonneg_right (abs_nonneg _)
        have h₃ : H * load n (A 0) |(y:ℝ) - z| (j+1) * A (j+1) ≤
            H * load n (A 0) (|(y:ℝ) - z| + |(x:ℝ) - y|) (j+1) * A (j+1) := by
          gcongr
          exact load_mono (abs_nonneg _) hv (j+1)
        have h₄ : 0 ≤ levels n H A (|(y:ℝ) - z| + |(x:ℝ) - y|) i j := by
          refine Finset.sum_nonneg fun l hl' => ?_
          have := one_pos.trans_le (T.one_le l ((Finset.mem_Icc.1 hl').2.trans hjJ))
          have := load_nonneg (B := A 0) T.level
            (add_nonneg (abs_nonneg ((y:ℝ) - z)) (abs_nonneg ((x:ℝ) - y))) l
          positivity
        have h₅ := hlast (|(y:ℝ) - z| + |(x:ℝ) - y|) (by positivity)
        rw [levels_succ (Nat.le_succ_of_le hij)]
        linarith
      · push Not at hsk
        rw [hk] at h hl ⊢
        obtain ⟨w, l, r, p, d, h₁, h₂, -, rfl⟩ :=
          runs_cut X (c := e + k * (t / 2 ^ j)) (by linarith) (by linarith) h
        have g₁ := T.piece (s := k * (t / 2 ^ j)) hj hm (by rw [hc]; positivity)
          (by rw [hk]; linarith) (by rw [hk]; linarith) (by rwa [hk])
        rw [hk] at g₁
        obtain ⟨V, hV, g₂⟩ := ih hjJ k (by omega) s hs hsk.le (by linarith) r x w p h₂
        have hV0 := (abs_nonneg _).trans hV
        refine ⟨|(w:ℝ) - y| + V, by linarith [abs_sub_le (x:ℝ) w y], ?_⟩
        have p₁ := T.price (Nat.le_succ_of_le hij) hj (abs_nonneg ((w:ℝ) - y))
        have l₁ : H * load n (A 0) |(y:ℝ) - z| (j+1) * A (j+1) ≤
            H * load n (A 0) (|(y:ℝ) - z| + (|(w:ℝ) - y| + V)) (j+1) * A (j+1) := by
          gcongr
          exact load_mono (abs_nonneg _) (by linarith [abs_nonneg ((w:ℝ) - y)]) (j+1)
        have l₂ := T.levels_mono (i := i) (w := |(y:ℝ) - z| + (|(w:ℝ) - y| + V))
          (add_nonneg (abs_nonneg ((w:ℝ) - z)) hV0) (by linarith [abs_sub_le (w:ℝ) y z]) hjJ
        have l₃ := hlast (|(y:ℝ) - z| + (|(w:ℝ) - y| + V)) (by positivity)
        have hg : gain X (k * (t / 2 ^ j) + t / 2 ^ (j+1) - s) (p + d) =
            gain X (k * (t / 2 ^ j) - s) p +
              gain X (k * (t / 2 ^ j) + t / 2 ^ (j+1) - k * (t / 2 ^ j)) d := by
          rw [← gain_add]
          congr 1
          ring
        rw [levels_succ (Nat.le_succ_of_le hij), hg, add_div]
        linarith

end Tests

end TetrominoDeposition.Mix.PathMotion
