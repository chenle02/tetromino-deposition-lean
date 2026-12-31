/-
Le Chen. T:sh-order. One event for all estimates, and what holds on it. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.SlabLocalTarget
public import TetrominoDeposition.Sh.Slab.Closure
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Endgame.LocalClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

universe u

namespace Gains

variable {ρ v A B B' z m r : ℝ} {n : Counts} {s : Time} {y : ℤ} {X : Profile ℝ} {t : ℕ}

lemma move_best (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) {u : Time} (hu : u ≤ s) {cs : List ℤ}
    {x : ℤ} {q : ℝ} (h : moves ρ n full u y (Ioc u s) cs x q) :
    ∃ a : ℝ, best ρ n full u s x y = ↑a ∧ q ≤ a := by
  obtain ⟨-, hb⟩ := pathLayer.{0}.2.2.2.2.1 ρ hρ
  obtain ⟨-, hb⟩ := hb n hn full
  obtain ⟨-, -, hb, -⟩ := hb u s hu y
  have hq : q ∈ valuesAt ρ n full u s x y := ⟨cs, h⟩
  have hne : best ρ n full u s x y ≠ ⊥ := fun he => by
    have := (hb x).1.1 he
    rw [this] at hq; exact hq
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hne
  exact ⟨a, ha.symm, (((hb x).2.1 a).1 ha.symm).2 hq⟩

lemma run_win (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (s : Time) (y : ℤ) (X : Profile ℝ) :
    ∃ (x : ℤ) (a : ℝ), best ρ n full 0 s x y = ↑a ∧ run ρ n full 0 X s y = X x + a := by
  obtain ⟨-, hb⟩ := pathLayer.{0}.2.2.2.2.1 ρ hρ
  obtain ⟨-, hb⟩ := hb n hn full
  obtain ⟨-, -, hb, hm⟩ := hb 0 s bot_le y
  obtain ⟨x, q, cs, h, he⟩ := (hm X).1
  obtain ⟨a, ha, hq⟩ := move_best hρ hn bot_le h
  obtain ⟨cs', h'⟩ := (((hb x).2.1 a).1 ha).1
  have := (hm X).2 ⟨x, a, cs', h', rfl⟩
  exact ⟨x, a, ha, by linarith⟩

lemma run_ge (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) {x : ℤ} {a : ℝ}
    (h : best ρ n full 0 s x y = ↑a) (X : Profile ℝ) : X x + a ≤ run ρ n full 0 X s y := by
  obtain ⟨-, hb⟩ := pathLayer.{0}.2.2.2.2.1 ρ hρ
  obtain ⟨-, hb⟩ := hb n hn full
  obtain ⟨-, -, hb, hm⟩ := hb 0 s bot_le y
  obtain ⟨cs', h'⟩ := (((hb x).2.1 a).1 h).1
  exact (hm X).2 ⟨x, a, cs', h', rfl⟩

lemma gain_eq : slabGain ρ v n full s y X = run ρ n full 0 X s y - s * v - X y := by
  simp [slabGain, centred]

def Sized (A B B' : ℝ) : Prop := 1 ≤ B ∧ 1 ≤ B' ∧ B' ≤ A * B

/-- The event on which every estimate of the unit holds, at the output (s,y) and the level z. -/
def Safe (ρ v A B B' : ℝ) (n : Counts) (s : Time) (y : ℤ) (z : ℝ) (X : Profile ℝ) : Prop :=
  good n ∧ linearProfile A B z y X ∧ ¬excess ρ v n s y B' z ∧
    s * v - run ρ n full 0 0 s y ≤ z * B'

def wide (A : ℝ) : ℝ := 8 * A ^ 2 + 1

lemma wide_one (A : ℝ) : 1 ≤ wide A := by unfold wide; nlinarith [sq_nonneg A]

lemma dist_nonneg (x y : ℤ) : 0 ≤ distance x y := abs_nonneg _

lemma later (hA : 1 ≤ A) (hb : Sized A B B') (hz : 1 ≤ z) (hw : Safe ρ v A B B' n s y z X)
    {u : Time} {i : ℤ} {j : ℝ} (hu : u ≤ s) (hj : best ρ n full u s i y = ↑j) :
    4 * A * B * (j - ((s : ℝ) - u) * v + (X i - X y)) + distance i y ≤ wide A * z * B ^ 2 := by
  have hp := pay_distance hA hb.2.1 hb.2.2 hz (dist_nonneg i y) (u := j - ((s : ℝ) - u) * v)
    (le_of_not_gt fun h => hw.2.2.1 ⟨u, hu, i, j, hj, h⟩)
  have hB := hb.1
  have hx := (mul_le_mul_of_nonneg_left (le_abs_self (X i - X y))
    (by positivity : 0 ≤ 4 * A * B)).trans (hw.2.1 i)
  have h0 : 0 ≤ A ^ 2 * z * B ^ 2 := by positivity
  unfold wide
  linarith only [hp, hx, h0]

lemma lower (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hb : Sized A B B') (hz : 1 ≤ z)
    (hw : Safe ρ v A B B' n s y z X) :
    -(wide A * z * B ^ 2) ≤ 4 * A * B * slabGain ρ v n full s y X := by
  obtain ⟨x, a, ha, he⟩ := run_win hρ hw.1 s y 0
  have hl := hw.2.2.2
  rw [he, Pi.zero_apply, zero_add] at hl
  have hB := hb.1
  have hB' := hb.2.1
  have hp : a - ((s : ℝ) - 0) * v + distance x y / (2 * B') ≤ z * B' :=
    le_of_not_gt fun h => hw.2.2.1 ⟨0, bot_le, x, a, ha, by simpa using h⟩
  have hd : distance x y ≤ 4 * z * B' ^ 2 := by
    have : distance x y / (2 * B') ≤ 2 * z * B' := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hd' : distance x y ≤ 4 * z * (A * B) ^ 2 :=
    hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb.2.2 2) (by positivity))
  have hg := run_ge hρ hw.1 ha X
  have hx := (mul_le_mul_of_nonneg_left (neg_le_abs (X x - X y)) (by positivity :
    0 ≤ 4 * A * B)).trans (hw.2.1 x)
  have hf : -(z * (A * B)) + (X x - X y) ≤ slabGain ρ v n full s y X := by
    rw [gain_eq]
    linarith only [hl, hg, mul_le_mul_of_nonneg_left hb.2.2 (show 0 ≤ z by positivity)]
  unfold wide
  linarith only [hd', hx, mul_le_mul_of_nonneg_left hf (show 0 ≤ 4 * A * B by positivity)]

lemma upper (hA : 1 ≤ A) (hb : Sized A B B') (hz : 1 ≤ z) (hw : Safe ρ v A B B' n s y z X)
    {x : ℤ} {a : ℝ} (ha : best ρ n full 0 s x y = ↑a) (he : run ρ n full 0 X s y = X x + a) :
    4 * A * B * slabGain ρ v n full s y X + distance x y ≤ wide A * z * B ^ 2 := by
  have h : 4 * A * B * (a - ((s : ℝ) - 0) * v + (X x - X y)) + distance x y ≤
      wide A * z * B ^ 2 :=
    later hA hb hz hw (u := 0) bot_le ha
  rw [gain_eq, he]
  linarith only [h]

lemma both (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hb : Sized A B B') (hz : 1 ≤ z)
    (hw : Safe ρ v A B B' n s y z X) :
    4 * A * B * |slabGain ρ v n full s y X| ≤ wide A * z * B ^ 2 := by
  have hB := hb.1
  rw [← abs_of_nonneg (show 0 ≤ 4 * A * B by positivity), ← abs_mul, abs_le]
  refine ⟨lower hρ hA hb hz hw, ?_⟩
  obtain ⟨x, a, ha, he⟩ := run_win hρ hw.1 s y X
  exact (le_add_of_nonneg_right (dist_nonneg x y)).trans (upper hA hb hz hw ha he)

lemma norm (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hb : Sized A B B') (hz : 1 ≤ z)
    (hw : Safe ρ v A B B' n s y z X) : |slabGain ρ v n full s y X| ≤ wide A * B * z := by
  have hB := hb.1
  have h := both hρ hA hb hz hw
  apply le_of_mul_le_mul_left _ (show 0 < B by positivity)
  linarith only [h, mul_le_mul_of_nonneg_right (show 1 ≤ 4 * A by linarith)
    (show 0 ≤ B * |slabGain ρ v n full s y X| by positivity)]

lemma start_stays (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hb : Sized A B B') (hz : 1 ≤ z)
    (hw : Safe ρ v A B B' n s y z X) (hm : 2 * wide A * z ≤ m) :
    ¬exits ρ .start y (m * B ^ 2) n full s X := by
  rintro ⟨cs, x, q, hp, ho, he⟩
  apply ho
  change distance x y ≤ _
  obtain ⟨a, ha, hq⟩ := move_best hρ hw.1 bot_le hp
  have hr := run_ge hρ hw.1 ha X
  linarith only [upper hA hb hz hw ha (by linarith), lower hρ hA hb hz hw,
    mul_le_mul_of_nonneg_right hm (sq_nonneg B)]

def reach (A v : ℝ) : ℝ := 3 * wide A + 4 * A * |v|

lemma reach_one (hA : 1 ≤ A) (v : ℝ) : 1 ≤ reach A v := by
  unfold reach
  linarith only [wide_one A, show 0 ≤ 4 * A * |v| by positivity]

/-- At an exit the winning path passes a site next to the boundary, at some time below an integer
k ≤ 2t. If the event holds there too, the box was not that large. -/
lemma path_stays (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hb : Sized A B B')
    (hs : s ≤ 2 * (t : Time)) (hz : 1 ≤ z) (hw : Safe ρ v A B B' n s y z X)
    (hm : reach A v * z ≤ m)
    (hf : ∀ k : ℕ, k ≤ 2 * t → ∀ i : ℤ, (i = y + (⌊m * B ^ 2⌋₊ + 1 : ℕ) ∨
      i = y - (⌊m * B ^ 2⌋₊ + 1 : ℕ)) → Safe ρ v A B B' n k i z X) (c : Cut) :
    ¬exits ρ c y (m * B ^ 2) n full s X := by
  intro hex
  have hr : 0 ≤ reach A v * z :=
    zero_le_one.trans (one_le_mul_of_one_le_of_one_le (reach_one hA _) hz)
  have hR : 0 ≤ m * B ^ 2 := mul_nonneg (hr.trans hm) (sq_nonneg _)
  have hex' : exits ρ .path y (m * B ^ 2) n full s X := by
    cases c with
    | start => exact (slabPaths.2.1 ρ hρ n hw.1 full X s y _ hR).2.2 hex
    | path => exact hex
  obtain ⟨i, τ, a, hτ, h1, h2, ha, he⟩ := slabPaths.2.2.1 ρ hρ n hw.1 full X s y _ hR hex'
  obtain ⟨k, hk, huk, hku⟩ := round_up (hτ.trans hs)
  have hi : i = y + (⌊m * B ^ 2⌋₊ + 1 : ℕ) ∨ i = y - (⌊m * B ^ 2⌋₊ + 1 : ℕ) := by
    have e : distance i y = ((i - y).natAbs : ℝ) := by
      unfold distance; rw [Nat.cast_natAbs]; push_cast; rfl
    rw [e] at h1 h2
    have g1 : ⌊m * B ^ 2⌋₊ < (i - y).natAbs := (Nat.floor_lt hR).2 h1
    have g2 : (i - y).natAbs ≤ ⌊m * B ^ 2⌋₊ + 1 := by
      have : (i - y).natAbs - 1 ≤ ⌊m * B ^ 2⌋₊ := Nat.le_floor (by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith)
      omega
    omega
  have hsafe := hf k hk i hi
  have hmono := ((slabPaths.1 ρ hρ n hw.1 full v X 0 τ k bot_le huk).2.2 i).2
  have hd : ((k : ℝ) - (τ : ℝ)) * v ≤ |v| := by
    have h₀ : (τ : ℝ) ≤ k := by
      simpa only [← NNReal.coe_le_coe, NNReal.coe_natCast] using huk
    exact (mul_le_mul_of_nonneg_left (le_abs_self v) (by linarith)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  have hc : slabGain ρ v n full s y X ≤ slabGain ρ v n full k i X + |v| +
      (a - ((s : ℝ) - τ) * v + (X i - X y)) := by
    rw [gain_eq, gain_eq, he, NNReal.coe_natCast]
    linarith only [hmono, hd]
  have hB := hb.1
  have hf' : 0 ≤ 4 * A * B := by positivity
  have h₂ : B ≤ z * B ^ 2 :=
    le_trans (show B ≤ B ^ 2 by nlinarith) (le_mul_of_one_le_left (sq_nonneg _) hz)
  have hdist : distance i y ≤ reach A v * z * B ^ 2 := by
    unfold reach
    linarith only [later hA hb hz hw hτ ha, lower hρ hA hb hz hw, both hρ hA hb hz hsafe,
      mul_le_mul_of_nonneg_left hc hf',
      mul_le_mul_of_nonneg_left (le_abs_self (slabGain ρ v n full k i X)) hf',
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4 * A * |v| by positivity)]
  exact h1.not_ge (hdist.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg B)))

def crude (A v : ℝ) : ℝ := wide A + 2 * |v|

lemma crude_pos (A v : ℝ) : 0 < crude A v := by
  unfold crude; linarith [wide_one A, abs_nonneg v]

lemma loss_bound (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hb : Sized A B B') (ht : B ≤ t)
    (hs : s ≤ 2 * (t : Time)) (hz : 1 ≤ z) (hw : Safe ρ v A B B' n s y z X) (hr : 0 ≤ r)
    (k : Cut) :
    |run ρ n full 0 X s y - boxed ρ k y r n full s X| ≤ crude A v * t * z := by
  have hg := (le_abs_self _).trans (norm hρ hA hb hz hw)
  have hb1 := wide_one A
  have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ wide A * z by positivity)
  have h₂ : (s : ℝ) * v ≤ 2 * |v| * t * z := by
    have hs' : (s : ℝ) ≤ 2 * (t : ℝ) := by
      rw [← NNReal.coe_le_coe] at hs
      exact_mod_cast hs
    have h := (mul_le_mul_of_nonneg_left (le_abs_self v) s.2).trans
      (mul_le_mul_of_nonneg_right hs' (abs_nonneg _))
    rw [show 2 * (t : ℝ) * |v| = 2 * |v| * t by ring] at h
    exact h.trans (le_mul_of_one_le_right (by positivity) hz)
  obtain ⟨-, h3, h4, -⟩ := (slabPaths.2.1 ρ hρ n hw.1 full X s y r hr).1 k
  rw [abs_of_nonneg (sub_nonneg.mpr h4)]
  rw [gain_eq] at hg
  unfold crude
  linarith only [hg, h₁, h₂, h3]

end Gains
end TetrominoDeposition.Sh
