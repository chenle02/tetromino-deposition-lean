/-
Le Chen. The sum over earlier strip records uses the stopped past. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Interface
public import TetrominoDeposition.Cell.PhysicalScaleRatioIndep

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

variable {G : Reader} {t : Time} {v b ζ p l : ℝ}

def factor (G : Reader) (w : Time) (θ z : ℝ) (X : Counts × Marks) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ * G w z X))

def earlier (G : Reader) (t : Time) (b θ l ζ : ℝ) (j : ℕ) (z : ℝ)
    (X : Counts × Marks) : ℝ≥0∞ :=
  ∑' i : ℤ, penalty θ l ζ i * partition G t b θ l ζ X j (z + (1 + ζ * i) * b ^ 2)

lemma factor_meas (hg : Reads G t v b ζ p l) (w : Time) (θ z : ℝ) :
    Measurable (factor G w θ z) :=
  ((hg.meas w z).const_mul θ).exp.ennreal_ofReal

lemma partition_meas (hg : Reads G t v b ζ p l) (θ : ℝ) (j : ℕ) (z : ℝ) :
    Measurable (fun X => partition G t b θ l ζ X j z) := by
  induction j generalizing z with
  | zero => simp only [partition]; exact measurable_const
  | succ j ih =>
    simp only [partition]
    exact (factor_meas hg (j*t) θ z).mul
      (Measurable.tsum fun i => (ih (z + (1 + ζ * (i:ℤ)) * b ^ 2)).const_mul _)

lemma earlier_meas (hg : Reads G t v b ζ p l) (θ : ℝ) (j : ℕ) (z : ℝ) :
    Measurable (earlier G t b θ l ζ j z) := by
  unfold earlier
  exact Measurable.tsum fun i =>
    (partition_meas hg θ j (z + (1 + ζ * (i:ℤ)) * b ^ 2)).const_mul _

/-- A stop after all j intervals leaves every term unchanged. -/
lemma partition_stopped (hg : Reads G t v b ζ p l) (θ : ℝ) {n : Counts}
    (hn : ∀ i, Monotone (n i)) (a : Marks) (j : ℕ) (z : ℝ) {u : Time}
    (hu : j*t ≤ u) :
    partition G t b θ l ζ (stopped n a u) j z = partition G t b θ l ζ (n,a) j z := by
  induction j generalizing z with
  | zero => simp [partition]
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hu
    have hj : j*t ≤ u := le_trans le_self_add hu
    obtain ⟨F,_,hF⟩ := hg.past (j*t) z
    have he : G (j*t) z (stopped n a u) = G (j*t) z (n,a) := by
      rw [hF (stopped n a u).1 (stopped n a u).2,hF n a,Graphical.stop_twice hn a hu]
    simp only [partition,he,fun y => ih y hj]

end TetrominoDeposition.Cell.PhysicalStrictDrop
