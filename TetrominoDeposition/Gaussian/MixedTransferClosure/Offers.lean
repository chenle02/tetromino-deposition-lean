/-
Le Chen. Bounds for normalized offers on two profiles. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferTarget
public import TetrominoDeposition.Cell.SpatialOscillationSplit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian.Transfer

open Graphical Cell

/-- A normalized test for the whole range, including the nearest
neighbour and any deterministic real offers on the nonempty left set. -/
structure Test (m : ℕ) where
  k : ℕ
  low : 1 ≤ k
  high : k ≤ m
  I : Finset ℤ
  ne : I.Nonempty
  sub : I ⊆ Finset.Icc (-(m : ℤ)) 0
  f : ℤ → ℝ
  zero : I.sup' ne f = 0

variable {m : ℕ}

def Test.left (a : Test m) (X : Profile ℝ) :=
  offered a.I a.ne a.f X - X 0

def Test.prod (a : Test m) (X : Profile ℝ) :=
  a.left X * (X a.k - X 0)

lemma Test.measurable_prod (a : Test m) : Measurable a.prod := by
  let g (i : ℤ) (X : Profile ℝ) := X i + a.f i
  have h := Finset.measurable_sup' a.ne (f := g)
    (fun i _ => by unfold g; fun_prop)
  have ho : Measurable (offered a.I a.ne a.f) := by
    convert h using 1
    funext X
    exact (Finset.sup'_apply a.ne g X).symm
  exact (ho.sub (measurable_pi_apply 0)).mul
    ((measurable_pi_apply _).sub (measurable_pi_apply 0))

lemma Test.k_bound (a : Test m) (X : Profile ℝ) :
    |X a.k - X 0| ≤ oscillation m 0 X := by
  have h := a.high
  exact SpatialOscillation.inside X (by omega) (by omega)

lemma Test.left_bound (a : Test m) (X : Profile ℝ) :
    |a.left X| ≤ oscillation m 0 X := by
  have hb (i : ℤ) (hi : i ∈ a.I) : |X i - X 0| ≤ oscillation m 0 X := by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp (a.sub hi)
    exact SpatialOscillation.inside X (by omega) (by omega)
  unfold left offered
  refine abs_le.mpr ⟨?_, ?_⟩
  · obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' a.ne a.f
    have h' := Finset.le_sup' (fun j => X j + a.f j) hi
    linarith only [h', (abs_le.mp (hb i hi)).1, h, a.zero]
  · obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' a.ne (fun j => X j + a.f j)
    linarith only [h, (abs_le.mp (hb i hi)).2, Finset.le_sup' a.f hi, a.zero]

lemma Test.prod_bound (a : Test m) (X : Profile ℝ) :
    |a.prod X| ≤ oscillation m 0 X ^ 2 := by
  rw [prod, abs_mul, sq]
  exact mul_le_mul (a.left_bound X) (a.k_bound X) (abs_nonneg _)
    (SpatialOscillation.osc_pos _ _ _)

/-- The same offers on both profiles give a bound independent of their range. -/
lemma Test.left_move (a : Test m) {X Y : Profile ℝ} {R : ℝ}
    (h : ∀ i ∈ radius m, |(X i - X 0) - (Y i - Y 0)| ≤ R) :
    a.left X - a.left Y ≤ R := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' a.ne (fun j => X j + a.f j)
  obtain ⟨lo, hi'⟩ := Finset.mem_Icc.mp (a.sub hi)
  have hm := h i (Finset.mem_Icc.mpr ⟨lo, by omega⟩)
  unfold left offered
  linarith only [(abs_le.mp hm).2, hmax, Finset.le_sup' (fun j => Y j + a.f j) hi]

lemma Test.prod_move (a : Test m) {X Y : Profile ℝ} {R : ℝ}
    (h : ∀ i ∈ radius m, |(X i - X 0) - (Y i - Y 0)| ≤ R) :
    |a.prod X - a.prod Y| ≤ (oscillation m 0 X + oscillation m 0 Y) * R := by
  have ha : |a.left X - a.left Y| ≤ R := by
    have hb := a.left_move (X := Y) (Y := X) (R := R) fun i hi => by
      rw [abs_sub_comm]
      exact h i hi
    exact abs_le.mpr ⟨by linarith only [hb], a.left_move h⟩
  have hk : (a.k : ℤ) ∈ radius m := by
    have := a.high
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [show a.prod X - a.prod Y =
    (X a.k - X 0) * (a.left X - a.left Y) +
    a.left Y * ((X a.k - X 0) - (Y a.k - Y 0)) by unfold prod; ring, add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (a.k_bound X) ha (abs_nonneg _) (SpatialOscillation.osc_pos _ _ _))
    (mul_le_mul (a.left_bound Y) (h _ hk) (abs_nonneg _) (SpatialOscillation.osc_pos _ _ _))

end TetrominoDeposition.Gaussian.Transfer
