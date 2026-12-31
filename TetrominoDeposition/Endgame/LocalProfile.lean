/-
Le Chen. An affine bound on all displacements from a fixed site. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalAnnulus

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

def linearProfile (A B z : ℝ) (y : ℤ) (X : Profile ℝ) : Prop :=
  ∀ i, 4*A*B * |X i-X y| ≤ z*B^2 + distance i y

def oscEvent (A B z : ℝ) (y : ℤ) (k : ℕ) : Set (Profile ℝ) :=
  {X | ((k:ℝ)+1)*z*B/(4*A) < Gaussian.oscillation ⌈((k:ℝ)+1)*z*B^2⌉₊ y X}

lemma inside_osc {i : ℤ} {n : ℕ} (h : distance i y ≤ n) (X : Profile ℝ) :
    |X i-X y| ≤ Gaussian.oscillation n y X := by
  have hd : |i-y| ≤ (n:ℤ) := by
    unfold distance at h
    exact_mod_cast h
  have hi : i-y ∈ Gaussian.radius n :=
    Finset.mem_Icc.mpr (abs_le.mp hd)
  have hf := Finset.le_sup' (fun j => |X (y+j)-X y|) hi
  rw [show y+(i-y)=i by omega] at hf
  exact hf

lemma outside_cover (hA : 1 ≤ A) (hB : 1 ≤ B) (hz : 1 ≤ z) :
    {X | ¬ linearProfile A B z y X} ⊆ ⋃ k, oscEvent A B z y k := by
  intro X hx
  simp only [mem_ofPred_eq,linearProfile,not_forall,not_le] at hx
  obtain ⟨i,hi⟩ := hx
  have hp : 0 < z * B^2 := by positivity
  let k := ⌊distance i y / (z * B^2)⌋₊
  have hlo : (k:ℝ) * (z * B^2) ≤ distance i y :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (abs_nonneg _) hp.le))
  have hhi : distance i y < ((k:ℝ)+1) * (z * B^2) :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  rw [← mul_assoc] at hhi
  refine mem_iUnion.mpr ⟨k, lt_of_lt_of_le ?_ (inside_osc (hhi.le.trans (Nat.le_ceil _)) X)⟩
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ B by positivity)
  linarith only [hlo,hi]

end TetrominoDeposition.Endgame
