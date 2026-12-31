/-
Le Chen. Unit A3 AffineCombination: concrete mesh numbers, block start times and relative
centres on a slab. With `|ν| * dS ≤ 1` the integer centre `⌊ν*(T - k*dS)⌋` lies within 2 of
`ν*(T - s)` at every sticky cut `s` whose physical time lies in block `k`'s physical interval.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.StairTest
public import TetrominoDeposition.Speed.AffineCombination.MeshStair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma exists_mesh_N (ν T : ℝ) (hT : 0 < T) :
    ∃ N : ℕ, 1 ≤ N ∧ |ν| * (T / (N : ℝ)) ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|ν| * T)
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hN1 : 1 ≤ N := by exact_mod_cast (show 0 < N by exact_mod_cast hN0)
  refine ⟨N, hN1, ?_⟩
  have hdiv : |ν| * T / (N : ℝ) < 1 := (div_lt_one hN0).mpr hN
  rw [mul_div_assoc] at hdiv
  linarith only [hdiv.le]

lemma physical_coe_real {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {s : ℝ} (hs : 0 ≤ s) : (X.physical s : ℝ) = s / (X.α : ℝ) := by
  have h : (0 : ℝ) ≤ s / (X.α : ℝ) := div_nonneg hs X.pos.le
  rw [Diagram.physical, Real.coe_toNNReal _ h]

def meshD (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)

lemma meshD_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) :
    0 < meshD T N := by
  unfold meshD
  apply div_pos hT
  exact_mod_cast (show 0 < N by omega)

def meshDP {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (T : ℝ) (N : ℕ) : Time := X.physical (meshD T N)

lemma meshDP_pos {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) : 0 < meshDP X T N := by
  unfold meshDP Diagram.physical
  exact (Real.toNNReal_pos).mpr (div_pos (meshD_pos hT hN) X.pos)

def meshCuts {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (T : ℝ) (N : ℕ) (aP : Time) (k : ℕ) : Time :=
  aP + X.physical ((k : ℝ) * meshD T N)

lemma meshCuts_step {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) (aP : Time) (k : ℕ) :
    meshCuts X T N aP (k + 1) = meshCuts X T N aP k + meshDP X T N := by
  have hdS := meshD_pos hT hN
  unfold meshCuts meshDP
  have harg : (((k + 1 : ℕ) : ℝ) * meshD T N) =
      (k : ℝ) * meshD T N + meshD T N := by push_cast; ring
  rw [harg, X.physical_add (mul_nonneg (Nat.cast_nonneg k) hdS.le) hdS.le]
  exact (add_assoc aP (X.physical ((k : ℝ) * meshD T N)) (X.physical (meshD T N))).symm

lemma meshCuts_mono {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) (aP : Time) :
    Monotone (meshCuts X T N aP) := by
  apply StrictMono.monotone
  apply strictMono_nat_of_lt_succ
  intro k
  rw [meshCuts_step X hT hN aP k]
  exact lt_add_of_pos_right _ (meshDP_pos X hT hN)

lemma meshCuts_zero {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (T : ℝ) (N : ℕ) (aP : Time) : meshCuts X T N aP 0 = aP := by
  simp [meshCuts, physical_zero_a3]

lemma meshCuts_last {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {T : ℝ} {N : ℕ} (hN : 1 ≤ N) (aP : Time) :
    meshCuts X T N aP N = aP + X.physical T := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have he : (N : ℝ) * meshD T N = T := by
    unfold meshD
    field_simp
  simp only [meshCuts]
  rw [he]

def relFrozen (ν T dS : ℝ) (k : ℕ) : ℤ := ⌊ν * (T - (k : ℝ) * dS)⌋

lemma frozen_line_bound {ν T dS : ℝ} (hνdS : |ν| * dS ≤ 1)
    {j : ℕ} {s : ℝ}
    (hsl : (j : ℝ) * dS ≤ s) (hru : s ≤ (j : ℝ) * dS + dS) :
    |((relFrozen ν T dS j : ℤ) : ℝ) - ν * (T - s)| ≤ 2 := by
  unfold relFrozen
  let x0 := ν * (T - (j : ℝ) * dS)
  have hf1 := Int.floor_le x0
  have hf2 := Int.lt_floor_add_one x0
  have hsk0 : 0 ≤ s - (j : ℝ) * dS := by linarith only [hsl]
  have hsk1 : s - (j : ℝ) * dS ≤ dS := by linarith only [hru]
  have hdiff : x0 - ν * (T - s) = ν * (s - (j : ℝ) * dS) := by
    simp only [x0]
    ring
  have habs : |ν * (s - (j : ℝ) * dS)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hsk0]
    calc |ν| * (s - (j : ℝ) * dS) ≤ |ν| * dS :=
          mul_le_mul_of_nonneg_left hsk1 (abs_nonneg ν)
      _ ≤ 1 := hνdS
  have hline : |x0 - ν * (T - s)| ≤ 1 := by rw [hdiff]; exact habs
  rw [abs_le] at hline ⊢
  have hcast : ((⌊x0⌋ : ℤ) : ℝ) = (⌊x0⌋ : ℝ) := rfl
  rw [hcast]
  constructor <;> linarith only [hline.1, hline.2, hf1, hf2]

lemma meshCuts_hline {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {ν T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) (hνdS : |ν| * meshD T N ≤ 1)
    (a_base : Time) {j : ℕ} (_hj : j < N) {s : ℝ} (hs : s ∈ Icc 0 T)
    (h1 : meshCuts X T N a_base j ≤ a_base + X.physical s)
    (h2 : a_base + X.physical s ≤ meshCuts X T N a_base (j + 1)) :
    |((relFrozen ν T (meshD T N) j : ℤ) : ℝ) - ν * (T - s)| ≤ 2 := by
  have hdS := meshD_pos hT hN
  have hα := X.pos
  have e1 : ((meshCuts X T N a_base j : Time) : ℝ) =
      (a_base : ℝ) + ((j : ℝ) * meshD T N) / (X.α : ℝ) := by
    simp only [meshCuts, NNReal.coe_add, physical_coe_real X (mul_nonneg (Nat.cast_nonneg j) hdS.le)]
  have e2 : ((meshCuts X T N a_base (j + 1) : Time) : ℝ) =
      (a_base : ℝ) + ((j : ℝ) * meshD T N + meshD T N) / (X.α : ℝ) := by
    simp only [meshCuts, NNReal.coe_add, physical_coe_real X (mul_nonneg (Nat.cast_nonneg (j+1)) hdS.le)]
    congr 2
    push_cast
    ring
  have es : ((a_base + X.physical s : Time) : ℝ) =
      (a_base : ℝ) + s / (X.α : ℝ) := by
    simp only [NNReal.coe_add, physical_coe_real X hs.1]
  have hr1 : (a_base : ℝ) + ((j : ℝ) * meshD T N) / (X.α : ℝ) ≤
      (a_base : ℝ) + s / (X.α : ℝ) := by
    rw [← e1, ← es]
    exact_mod_cast h1
  have hr2 : (a_base : ℝ) + s / (X.α : ℝ) ≤
      (a_base : ℝ) + ((j : ℝ) * meshD T N + meshD T N) / (X.α : ℝ) := by
    rw [← e2, ← es]
    exact_mod_cast h2
  have hsl : (j : ℝ) * meshD T N ≤ s := by
    have h := (div_le_div_iff_of_pos_right hα).mp (by linarith only [hr1] :
      ((j : ℝ) * meshD T N) / (X.α : ℝ) ≤ s / (X.α : ℝ))
    exact h
  have hru : s ≤ (j : ℝ) * meshD T N + meshD T N := by
    have h := (div_le_div_iff_of_pos_right hα).mp (by linarith only [hr2] :
      s / (X.α : ℝ) ≤ ((j : ℝ) * meshD T N + meshD T N) / (X.α : ℝ))
    exact h
  exact frozen_line_bound hνdS hsl hru

end A3
end Rays
end TetrominoDeposition.Speed
