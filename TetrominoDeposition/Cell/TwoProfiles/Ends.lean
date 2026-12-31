/-
Le Chen. Variation between the ends: the deterministic bound. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Excess
public import TetrominoDeposition.Cell.TwoProfiles.Variation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Finset

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

variable {n : Counts} {b : Marks} {t : Time}

/-- If one start x reaches both 0 and m, the difference U of the heights from
X and from flat data varies on [0,m] by at most U(0)+U(m)-2X(x) plus twice
the two flat losses of the routes from x. -/
theorem ends_variation (hn : good n) (X : Profile ℝ) {x : ℤ} {m : ℕ}
    (h0 : passage n b 0 t x 0 ≠ ⊥) (hm : passage n b 0 t x m ≠ ⊥) :
    let U := fun i : ℤ => flow realStep n b 0 X t i - flow realStep n b 0 0 t i
    ∑ i ∈ range m, |U ((i:ℤ)+1) - U i| ≤ U 0 + U m - 2 * X x +
      2 * ((flow realStep n b 0 0 t 0 - fromStart n b t x 0) +
        (flow realStep n b 0 0 t m - fromStart n b t x m)) := by
  intro U
  have hr : ∀ k : ℕ, k ≤ m → passage n b 0 t x k ≠ ⊥ := fun k hk =>
    reach_between hn (zero_le (a := t)) h0 hm (by positivity) (by exact_mod_cast hk)
  let A := fun k : ℕ => sideExcess true n b t X x k
  let B := fun k : ℕ => sideExcess false n b t X x k
  let A' := fun k : ℕ => sideExcess true n b t 0 x k
  let B' := fun k : ℕ => sideExcess false n b t 0 x k
  have mono : ∀ (Y : Profile ℝ) (k : ℕ), k < m →
      sideExcess true n b t Y x ((k+1 : ℕ):ℤ) ≤ sideExcess true n b t Y x k ∧
      sideExcess false n b t Y x k ≤ sideExcess false n b t Y x ((k+1 : ℕ):ℤ) :=
    fun Y k hk => ⟨left_antitone hn (hr k hk.le) (hr (k+1) hk) (by omega),
      right_monotone hn (hr k hk.le) (hr (k+1) hk) (by omega)⟩
  have hv := variation_sub_le (A := A) (B := B) (A' := A') (B' := B') m (X x)
    (fun k hk => (mono X k hk).1) (fun k hk => (mono X k hk).2)
    (fun k hk => (mono 0 k hk).1) (fun k hk => (mono 0 k hk).2)
    (sideExcess_nonneg hn true (hr m le_rfl)) (sideExcess_nonneg hn false (hr 0 (by omega)))
    (sideExcess_nonneg hn true (hr m le_rfl)) (sideExcess_nonneg hn false (hr 0 (by omega)))
  have hU : ∀ k : ℕ, k ≤ m →
      U k = max (A k) (B k) - max (A' k) (B' k) + X x := by
    intro k hk
    have e1 := height_eq_max (X := X) hn (hr k hk)
    have e2 := height_eq_max (X := (0 : Profile ℝ)) hn (hr k hk)
    simp only [Pi.zero_apply, sub_zero] at e2
    simp only [U, A, B, A', B']
    linarith
  have hsum : ∑ i ∈ range m, |U ((i:ℤ)+1) - U i| =
      ∑ i ∈ range m, |(max (A (i+1)) (B (i+1)) - max (A' (i+1)) (B' (i+1)) + X x) -
        (max (A i) (B i) - max (A' i) (B' i) + X x)| := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [← hU i hi'.le, ← hU (i+1) hi']
    push_cast
    rfl
  rw [hsum]
  refine hv.trans ?_
  have g0 := height_eq_max (X := X) hn (hr 0 (by omega))
  have gm := height_eq_max (X := X) hn (hr m le_rfl)
  have f0 := height_eq_max (X := (0 : Profile ℝ)) hn (hr 0 (by omega))
  have fm := height_eq_max (X := (0 : Profile ℝ)) hn (hr m le_rfl)
  simp only [Pi.zero_apply, sub_zero, Nat.cast_zero] at f0 fm g0
  have a0 := le_max_left (A 0) (B 0)
  have bm := le_max_right (A m) (B m)
  have a0' := le_max_left (A' 0) (B' 0)
  have bm' := le_max_right (A' m) (B' m)
  simp only [A, B, A', B', Nat.cast_zero] at a0 bm a0' bm' ⊢
  simp only [U]
  linarith

end TetrominoDeposition.Cell.TwoProfiles
