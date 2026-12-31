/-
Le Chen. L:word-projection. Book, Chapter 7. Successive fixed-count windows. Completing the
square leaves a new centre for the suffix that depends only on the exposed prefix.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjectionTarget
public import TetrominoDeposition.Ring.WordAverage
public import TetrominoDeposition.Ring.StationaryStep
public import TetrominoDeposition.Ring.Dynamics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open MeasureTheory Graphical TetrominoDeposition.Ring

def value {L : ℕ} (f : Surface L) (v : List (Letter L)) : ℝ := run v f 0

def level {L : ℕ} [NeZero L] (μ : Measure Mark) (f : Surface L) (n : ℕ) : ℝ :=
  avg L μ n (value f)

namespace Block

variable {L : ℕ} [NeZero L] {μ : Measure Mark} {k t : ℕ}

private lemma scale (a : ℝ) (F : List (Letter L) → ℝ) :
    avg L μ k (fun w => a * F w) = a * avg L μ k F :=
  integral_const_mul _ _

variable [IsProbabilityMeasure μ]

private lemma add_mean (F G : List (Letter L) → ℝ) :
    avg L μ k (fun w => F w + G w) = avg L μ k F + avg L μ k G :=
  integral_add Integrable.of_finite Integrable.of_finite

private lemma sub_mean (F G : List (Letter L) → ℝ) :
    avg L μ k (fun w => F w - G w) = avg L μ k F - avg L μ k G :=
  integral_sub Integrable.of_finite Integrable.of_finite

private lemma constant (a : ℝ) : avg L μ k (fun _ => a) = a := by
  rw [avg, integral_const, probReal_univ, one_smul]

private lemma lift_le {F G : List (Letter L) → ℝ} (h : ∀ w, F w ≤ G w) :
    avg L μ k F ≤ avg L μ k G :=
  integral_mono Integrable.of_finite Integrable.of_finite (fun u => h (List.ofFn u))

private lemma exchange (F : List (Letter L) → List (Letter L) → ℝ) :
    avg L μ k (fun w => avg L μ t (fun v => F w v)) =
      avg L μ t (fun v => avg L μ k (fun w => F w v)) := by
  unfold avg
  exact integral_integral_swap
    (f := fun (w : Fin k → Letter L) (v : Fin t → Letter L) => F (List.ofFn w) (List.ofFn v))
    Integrable.of_finite

private lemma extend (f : Surface L) :
    avg L μ k (fun w => Test.level μ (run w f) t) = Test.level μ f (k+t) := by
  simp only [Test.level, avg_add (stream_iid L μ) k t, value, run_append]
  rfl

private lemma square (U X : List (Letter L) → ℝ) (c d y z : ℝ) (hd : 0 ≤ d)
    (h₀ : avg L μ k U = 0) (h₂ : avg L μ k (fun w => U w ^ 2) ≤ z)
    (hy : y ≤ avg L μ k (fun w => X w * U w)) :
    2*d*y - d^2*z + avg L μ k (fun w => (X w - (c + d*U w))^2) ≤
      avg L μ k (fun w => (X w - c)^2) := by
  have he : (fun w => (X w - c)^2) = (fun w =>
      (X w - (c + d*U w))^2 + 2*d*(X w * U w) - 2*d*c*U w - d^2*U w^2) := by
    funext w
    ring
  rw [he]
  simp only [sub_mean, add_mean, scale, h₀, mul_zero, sub_zero]
  linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*d by positivity),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg d)]

def residual (μ : Measure Mark) (f : Surface L) (t : ℕ) (c : ℝ) : ℝ :=
  avg L μ t (fun v => (value f v - c)^2)

def gain (μ : Measure Mark) (n : ℕ) (d q : ℝ) (f : Surface L) (t : ℕ) : ℝ :=
  2*d*q*(5/6 + Test.level μ f t - Test.level μ f (t+n)) - d^2*(78*q*L)

lemma shift (n : ℕ) (d q : ℝ) (f : Surface L) :
    avg L μ k (fun w => gain μ n d q (run w f) t) = gain μ n d q f (k+t) := by
  simp only [gain, sub_mean, add_mean, scale, constant, extend, Nat.add_assoc]

lemma step {n : ℕ} {d q : ℝ} (U : List (Letter L) → ℝ) (hd : 0 ≤ d)
    (h₀ : avg L μ k U = 0) (h₂ : avg L μ k (fun w => U w ^ 2) ≤ 78*q*L)
    (f : Surface L) (c : ℝ) (t : ℕ)
    (hr : ∀ v, q * (5/6 + value f v - avg L μ n (fun w => value (run w f) v)) ≤
      avg L μ k (fun w => value (run w f) v * U w)) :
    gain μ n d q f t + avg L μ k (fun w => residual μ (run w f) t (c + d*U w)) ≤
      residual μ f (k+t) c := by
  have hp : avg L μ t (fun v =>
      2*d*(q * (5/6 + value f v - avg L μ n (fun w => value (run w f) v))) -
        d^2*(78*q*L) +
        avg L μ k (fun w => (value (run w f) v - (c + d*U w))^2)) ≤
      avg L μ t (fun v => avg L μ k (fun w => (value (run w f) v - c)^2)) :=
    lift_le fun v => square U (fun w => value (run w f) v) c d _ _ hd h₀ h₂ (hr v)
  have hn : avg L μ t (fun v => avg L μ n (fun w => value (run w f) v)) =
      Test.level μ f (t+n) := by
    rw [exchange, Nat.add_comm t n]
    exact extend f
  simp only [add_mean, sub_mean, scale, constant, hn] at hp
  rw [exchange (fun v w => (value (run w f) v - (c + d*U w))^2),
      exchange (fun v w => (value (run w f) v - c)^2)] at hp
  unfold gain residual
  rw [avg_add (stream_iid L μ) k t, mul_assoc (2*d) q]
  simpa only [Test.level, value, run_append] using hp

lemma accumulate {n : ℕ} {d q : ℝ} (U : List (Letter L) → ℝ) (hd : 0 ≤ d)
    (h₀ : avg L μ k U = 0) (h₂ : avg L μ k (fun w => U w ^ 2) ≤ 78*q*L)
    (hr : ∀ (f : Surface L) (v : List (Letter L)),
      q * (5/6 + value f v - avg L μ n (fun w => value (run w f) v)) ≤
      avg L μ k (fun w => value (run w f) v * U w))
    (j r : ℕ) (f : Surface L) (c : ℝ) :
    j * gain μ n d q f ((j-1)*k+r) ≤ residual μ f (j*k+r) c := by
  induction j generalizing f c with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  | succ j ih =>
    have old : avg L μ k (fun w => j * gain μ n d q (run w f) ((j-1)*k+r)) ≤
        avg L μ k (fun w => residual μ (run w f) (j*k+r) (c + d*U w)) :=
      lift_le fun w => ih (run w f) (c + d*U w)
    rw [scale, shift] at old
    have align : j * gain μ n d q f (k + ((j-1)*k+r)) =
        j * gain μ n d q f (j*k+r) := by
      cases j with
      | zero => simp
      | succ i =>
        rw [show i.succ - 1 = i by omega,
          show k + (i*k+r) = i.succ*k+r by rw [Nat.succ_mul]; omega]
    rw [align] at old
    rw [show j.succ - 1 = j by omega, show j.succ*k+r = k+(j*k+r) by rw [Nat.succ_mul]; omega,
      Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (add_le_add le_rfl old).trans (step U hd h₀ h₂ f c (j*k+r) (hr f))

end Block

lemma iterate {L : ℕ} [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ]
    {k n : ℕ} {q : ℝ} (U : List (Letter L) → ℝ)
    (h₀ : avg L μ k U = 0) (h₂ : avg L μ k (fun w => U w ^ 2) ≤ 78*q*L)
    (hr : ∀ (f : Surface L) (v : List (Letter L)),
      q * (5/6 + value f v - avg L μ n (fun w => value (run w f) v)) ≤
      avg L μ k (fun w => value (run w f) v * U w))
    (j r : ℕ) (f : Surface L) (c : ℝ) :
    j * (2*(1/(156*(L:ℝ)))*q*(5/6 + Test.level μ f ((j-1)*k+r) -
      Test.level μ f ((j-1)*k+r+n)) - (1/(156*(L:ℝ)))^2 * (78*q*L)) ≤
      avg L μ (j*k+r) (fun w => (value f w - c)^2) := by
  exact Block.accumulate U (d := 1/(156*(L:ℝ))) (by positivity) h₀ h₂ hr j r f c

end TetrominoDeposition.FiniteRing.Test
