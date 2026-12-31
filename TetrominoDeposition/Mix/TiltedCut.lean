/-
Le Chen. Towards L:mix-a38: a path is cut at the ages of a grid, its
parts are joined into blocks, and a block of a best path is a best path between its ends.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathPiece
public import TetrominoDeposition.Mix.TiltedParts
import TetrominoDeposition.Cell.CutRoute
import TetrominoDeposition.Cell.JoinRoute
import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.TiltedVariance

open Ages Graphical Cell
open Ages (Diagram)
open PathMotion (runs gain gain_add runs_cut physical_mono)
open Shells.Tilted (block)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma runs_join {ω : S} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {l l' : List ℤ} {x y z q k : ℤ}
    (h : runs X ω c b l z y k) (h' : runs X ω a c l' x z q) :
    runs X ω a b (l ++ l') x y (q + k) :=
  join_route (physical_mono X hac) (physical_mono X hcb) h h'

lemma runs_nil (ω : S) (a : ℝ) (x : ℤ) : runs X ω a a [] x x 0 := by
  unfold runs
  rw [Ioc_self]
  exact .stop fun u hu => absurd hu (notMem_empty u)

/-- A best score is attained by a path, and no path between the same ends has more launches. -/
theorem score_runs {ω : S} (hn : good (X.N ω)) {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) {x y : ℤ}
    {q : ℝ} (h : X.HasScore a p 0 x y ω q) :
    ∃ (cs : List ℤ) (k : ℤ), runs X ω a (a+p) cs x y k ∧ q = X.d * k - X.drift * p ∧
      ∀ (l : List ℤ) (j : ℤ), runs X ω a (a+p) l x y j → j ≤ k := by
  obtain ⟨k, hk, hq⟩ := h
  have hs := X.slab_start a p
  have hf := X.slab_finish ha hp
  obtain ⟨k', hk', cs, hr⟩ := optimal_weight hn (X.slab a p).property
    (by rw [hk]; exact WithBot.coe_ne_bot)
  have e : k' = k := WithBot.coe_injective (hk'.symm.trans hk)
  subst e
  rw [hs, hf] at hr
  refine ⟨cs, k', hr, by rw [hq, zero_mul, add_zero], fun l j hl => ?_⟩
  have hw : j ∈ weightsAt (X.N ω) (marks (X.B ω)) (X.slab a p).val.1
      (X.slab a p).val.2 x y := ⟨l, by rw [hs, hf]; exact hl⟩
  have := best_weight hn (X.slab a p).property hw
  rw [hk] at this
  exact WithBot.coe_le_coe.1 this

/-- The parts of a path over n intervals of length r. The part i has the ends s i and s (i+1). -/
def Parts (ω : S) (e r : ℝ) (m : ℕ) (s k : ℕ → ℤ) : Prop :=
  ∀ i < m, ∃ l, runs X ω (e + i * r) (e + (i+1:ℕ) * r) l (s i) (s (i+1)) (k i)

/-- The cuts of the path are at the sites s, with one word for the whole path. -/
lemma parts_exist {ω : S} {e r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ∀ {cs : List ℤ} {x y q : ℤ}, runs X ω e (e + m * r) cs x y q →
      ∃ s k : ℕ → ℤ, s 0 = x ∧ s m = y ∧ ∑ i ∈ Finset.range m, k i = q ∧
        Parts X ω e r m s k ∧ ∀ i ≤ m, ∃ (l l' : List ℤ) (a b : ℤ),
          runs X ω (e + i * r) (e + m * r) l (s i) y b ∧
            runs X ω e (e + i * r) l' x (s i) a ∧ cs = l ++ l' ∧ q = a + b := by
  induction m with
  | zero =>
    intro cs x y q h
    unfold runs at h
    rw [Nat.cast_zero, zero_mul, add_zero, Ioc_self] at h
    cases h with
    | stop _ =>
      refine ⟨fun _ => _, fun _ => 0, rfl, rfl, by simp, fun i hi => absurd hi (by simp), ?_⟩
      intro i hi
      obtain rfl := Nat.le_zero.1 hi
      refine ⟨[], [], 0, 0, runs_nil X ω _ _, ?_, rfl, rfl⟩
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact runs_nil X ω _ _
    | step hu => exact absurd hu (notMem_empty _)
  | succ m ih =>
    intro cs x y q h
    have h₁ : e ≤ e + m * r := le_add_of_nonneg_right (by positivity)
    have h₂ : e + m * r ≤ e + (m+1:ℕ) * r := by push_cast; nlinarith
    obtain ⟨z, l, l', p, j, hl, hl', rfl, rfl⟩ := runs_cut X h₁ h₂ h
    obtain ⟨s, k, h₀, hs, hk, hi, hcut⟩ := ih hl'
    refine ⟨Function.update s (m+1) y, Function.update k m j, ?_, Function.update_self .., ?_, ?_,
      ?_⟩
    · rw [Function.update_of_ne (Nat.succ_ne_zero m).symm, h₀]
    · rw [Finset.sum_range_succ, Function.update_self, ← hk]
      congr 1
      exact Finset.sum_congr rfl fun i hi =>
        Function.update_of_ne (Finset.mem_range.1 hi).ne _ _
    · intro i hin
      rcases Nat.lt_succ_iff_lt_or_eq.1 hin with hlt | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hi i hlt
      · rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega), hs]
        exact ⟨l, hl⟩
    · intro i him
      rcases Nat.le_succ_iff.1 him with hle | rfl
      · rw [Function.update_of_ne (by omega)]
        obtain ⟨l₁, l₂, a, b, h₃, h₄, rfl, rfl⟩ := hcut i hle
        have h₅ : e + i * r ≤ e + m * r := by
          have : (i:ℝ) ≤ m := by exact_mod_cast hle
          nlinarith
        exact ⟨l ++ l₁, l₂, a, b + j, runs_join X h₅ h₂ hl h₃, h₄, (List.append_assoc _ _ _).symm,
          add_assoc _ _ _⟩
      · rw [Function.update_self]
        exact ⟨[], l ++ l', p + j, 0, runs_nil X ω _ _, h, rfl, (add_zero _).symm⟩

variable {X}

/-- Consecutive parts form a path. -/
lemma Parts.join {ω : S} {e r : ℝ} (hr : 0 ≤ r) {m : ℕ} {s k : ℕ → ℤ}
    (h : Parts X ω e r m s k) (a : ℕ) : ∀ n : ℕ, a + n ≤ m →
      ∃ cs, runs X ω (e + a * r) (e + (a+n:ℕ) * r) cs (s a) (s (a+n))
        (∑ i ∈ Finset.range n, k (a+i)) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨[], by simpa using runs_nil X ω _ _⟩
  | succ n ih =>
    intro hn
    obtain ⟨cs, hc⟩ := ih (by omega)
    obtain ⟨l, hl⟩ := h (a+n) (by omega)
    refine ⟨l ++ cs, ?_⟩
    rw [Finset.sum_range_succ]
    refine runs_join X ?_ ?_ hl hc
    · push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    · push_cast; nlinarith

/-- The number of launches of a block of a path that is best between its ends. -/
lemma Parts.best {ω : S} {e r : ℝ} (hr : 0 ≤ r) {m : ℕ} {s k : ℕ → ℤ}
    (h : Parts X ω e r m s k)
    (ho : ∀ (l : List ℤ) (j : ℤ), runs X ω e (e + m * r) l (s 0) (s m) j →
      j ≤ ∑ i ∈ Finset.range m, k i)
    {a n : ℕ} (ha : a + n ≤ m) {l : List ℤ} {j : ℤ}
    (hl : runs X ω (e + a * r) (e + (a+n:ℕ) * r) l (s a) (s (a+n)) j) :
    j ≤ ∑ i ∈ Finset.range n, k (a+i) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨l₁, h₁⟩ := h.join hr 0 a (by omega)
  obtain ⟨l₂, h₂⟩ := h.join hr (a+n) b le_rfl
  rw [Nat.cast_zero, zero_mul, add_zero, zero_add] at h₁
  have e₁ : e ≤ e + a * r := le_add_of_nonneg_right (by positivity)
  have e₂ : e + a * r ≤ e + (a+n:ℕ) * r := by
    push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr]
  have e₃ : e + (a+n:ℕ) * r ≤ e + (a+n+b:ℕ) * r := by
    push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hr]
  have := ho _ _ (runs_join X (e₁.trans e₂) e₃ h₂ (runs_join X e₁ e₂ hl h₁))
  rw [Finset.sum_range_add, Finset.sum_range_add] at this
  simp only [zero_add] at this
  linarith

/-- The cost of the parts. -/
lemma cost_block (r : ℝ) (k : ℕ → ℤ) (a n : ℕ) :
    block (fun i => -gain X r (k i)) a n =
      -gain X (n * r) (∑ i ∈ Finset.range n, k (a+i)) := by
  induction n with
  | zero => simp [block, gain]
  | succ n ih =>
    rw [Shells.Tilted.block_add, Shells.Tilted.block_one, ih, Finset.sum_range_succ,
      show ((n+1:ℕ):ℝ) * r = n * r + r by push_cast; ring, gain_add]
    ring

lemma move_block (s : ℕ → ℤ) (a n : ℕ) :
    block (fun i => ((s (i+1) : ℝ) - s i)) a n = s (a+n) - s a := by
  have := Finset.sum_range_sub (fun i => (s (a+i) : ℝ)) n
  simpa [block, add_assoc] using this

/-- The path with one part replaced. -/
lemma Parts.replace {ω ω' : S} {e r : ℝ} (hr : 0 ≤ r) {m : ℕ} {s k : ℕ → ℤ}
    (h : Parts X ω e r m s k) {i : ℕ} (hi : i < m)
    (same : ∀ j < m, j ≠ i → ∀ (l : List ℤ) (x y q : ℤ),
      runs X ω (e + j * r) (e + (j+1:ℕ) * r) l x y q →
        runs X ω' (e + j * r) (e + (j+1:ℕ) * r) l x y q)
    {l : List ℤ} {j : ℤ} (hl : runs X ω' (e + i * r) (e + (i+1:ℕ) * r) l (s i) (s (i+1)) j) :
    ∃ cs, runs X ω' e (e + m * r) cs (s 0) (s m) (∑ i ∈ Finset.range m, k i - k i + j) := by
  have hp : Parts X ω' e r m s (Function.update k i j) := by
    intro a ha
    rcases eq_or_ne a i with rfl | hne
    · rw [Function.update_self]; exact ⟨l, hl⟩
    · rw [Function.update_of_ne hne]
      obtain ⟨l', h'⟩ := h a ha
      exact ⟨l', same a ha hne _ _ _ _ h'⟩
  obtain ⟨cs, hc⟩ := hp.join hr 0 m (by omega)
  rw [Nat.cast_zero, zero_mul, add_zero, zero_add] at hc
  refine ⟨cs, ?_⟩
  convert hc using 1
  simp only [zero_add]
  rw [Finset.sum_update_of_mem (Finset.mem_range.2 hi), ← Finset.add_sum_erase _ _
    (Finset.mem_range.2 hi), Finset.sdiff_singleton_eq_erase]
  ring

end TetrominoDeposition.Mix.TiltedVariance
