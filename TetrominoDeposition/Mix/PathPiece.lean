/-
Le Chen. Proof: a path over the last p units before an output age, off
the excess event, and the split of a path at finitely many ages. The gains of the parts add
up.
-/
module

public import TetrominoDeposition.Mix.PathShift
import TetrominoDeposition.Cell.CutRoute
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The reward of q launches over the sticky duration h, with the S mean and the speed removed. -/
def gain (h : ℝ) (q : ℤ) : ℝ := X.d * q - X.drift * h - h * X.speed 0

lemma gain_add (h k : ℝ) (q r : ℤ) : gain X (h+k) (q+r) = gain X h q + gain X k r := by
  simp only [gain, Int.cast_add]
  ring

/-- A path from the output y at the age b to the input x at the age a. -/
def runs (ω : S) (a b : ℝ) (cs : List ℤ) (x y q : ℤ) : Prop :=
  Route (X.N ω) (marks (X.B ω)) (X.physical a) y (Ioc (X.physical a) (X.physical b)) cs x q

lemma physical_mono : Monotone X.physical := fun _ _ h =>
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right h X.pos.le)

/-- Off the excess event each path into a site of [i, j] at the age e, of any length p ≤ r, has a
gain of at most z A less the price of its displacement. -/
lemma gain_le {ω : S} (hn : good (X.N ω)) {r e p A z : ℝ} {i j : ℤ}
    (h : ω ∉ X.excess 0 r (1/A) A 0 e z i j) (hp : 0 ≤ p) (hpr : p ≤ r) (hre : r ≤ e)
    {cs : List ℤ} {x y q : ℤ} (hy : y ∈ Icc i j) (hq : runs X ω (e-p) e cs x y q) :
    gain X p q + |(x:ℝ) - y| / (2*A) ≤ z * A := by
  have hs := X.slab_start (e-p) p
  have hf := X.slab_finish (sub_nonneg.2 (hpr.trans hre)) hp
  rw [sub_add_cancel] at hf
  have hw : q ∈ weightsAt (X.N ω) (marks (X.B ω)) (X.slab (e-p) p).val.1
      (X.slab (e-p) p).val.2 x y := by
    refine ⟨cs, ?_⟩
    rw [hs, hf]
    exact hq
  have hb₀ := best_weight hn (X.slab (e-p) p).property hw
  obtain ⟨k, hk, -⟩ := optimal_weight hn (X.slab (e-p) p).property
    (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hb₀)
  have hkq : q ≤ k := by
    rw [hk] at hb₀
    exact WithBot.coe_le_coe.1 hb₀
  have hle : X.d * q ≤ X.d * k :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hkq) X.d_pos.le
  have hb := not_lt.1 fun hlt => h ⟨p, ⟨hp, hpr⟩, y, hy, x, _, ⟨k, hk, rfl⟩, hlt⟩
  rw [zero_mul, zero_mul, sub_zero, add_zero] at hb
  have he : |(x:ℝ) - y| / (2*A) = 1/A/2 * |(x:ℝ) - y| := by
    rw [div_div, mul_comm A 2, one_div, div_eq_inv_mul]
  rw [he, gain]
  linarith

/-- The split of a path at one age between its ends. -/
lemma runs_cut {ω : S} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {cs : List ℤ} {x y q : ℤ}
    (h : runs X ω a b cs x y q) :
    ∃ z l r p k, runs X ω c b l z y k ∧ runs X ω a c r x z p ∧ cs = l ++ r ∧ q = p + k :=
  cut_route (physical_mono X hac) (physical_mono X hcb) h

/-- The split of a path at the ages c 0 ≥ c 1 ≥ ... ≥ c n. The site at the age c i is w i, and the
part between c (i+1) and c i has k i launches. -/
lemma runs_chain {ω : S} {c : ℕ → ℝ} (hc : Antitone c) (n : ℕ) :
    ∀ {cs : List ℤ} {x y q : ℤ}, runs X ω (c n) (c 0) cs x y q →
      ∃ w k : ℕ → ℤ, w 0 = y ∧ w n = x ∧ ∑ i ∈ Finset.range n, k i = q ∧
        ∀ i < n, ∃ l, runs X ω (c (i+1)) (c i) l (w (i+1)) (w i) (k i) := by
  induction n with
  | zero =>
    intro cs x y q h
    unfold runs at h
    rw [Ioc_self] at h
    cases h with
    | stop _ => exact ⟨fun _ => _, fun _ => 0, rfl, rfl, by simp,
        fun i hi => absurd hi (by simp)⟩
    | step hu => exact absurd hu (notMem_empty _)
  | succ n ih =>
    intro cs x y q h
    obtain ⟨z, l, r, p, k, hl, hr, -, rfl⟩ :=
      runs_cut X (hc n.le_succ) (hc n.zero_le) h
    obtain ⟨w, m, h₀, hw, hm, hi⟩ := ih hl
    refine ⟨Function.update w (n+1) x, Function.update m n p, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (Nat.succ_ne_zero n).symm, h₀]
    · exact Function.update_self ..
    · rw [Finset.sum_range_succ, Function.update_self, add_comm, ← hm]
      congr 1
      exact Finset.sum_congr rfl fun i hi =>
        Function.update_of_ne (Finset.mem_range.1 hi).ne _ _
    · intro i hin
      rcases Nat.lt_succ_iff_lt_or_eq.1 hin with hlt | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hi i hlt
      · rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega), hw]
        exact ⟨r, hr⟩

/-- The gains of the parts of a path add up to its gain. -/
lemma gain_chain (c : ℕ → ℝ) (k : ℕ → ℤ) (n : ℕ) :
    gain X (c 0 - c n) (∑ i ∈ Finset.range n, k i) =
      ∑ i ∈ Finset.range n, gain X (c i - c (i+1)) (k i) := by
  induction n with
  | zero => simp [gain]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, ← gain_add, sub_add_sub_cancel]

end TetrominoDeposition.Mix.PathMotion
