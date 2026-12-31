/-
Le Chen. Coverage and size of a quiet mesh cell. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.GridDef

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Cell (RecordZ stored)
open Graphical (Counts Time)

variable {a b t : ℝ} {n : ℕ} {X : AxisZ} {z : Tag}

lemma gridEdge_mono (hab : a < b) (n : ℕ) : Monotone (gridEdge a b n) :=
  fun _ _ h => add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sub_nonneg.mpr hab.le))
    (Nat.cast_nonneg _)) _

lemma gridEdge_zero (a b : ℝ) (n : ℕ) : gridEdge a b n 0 = a := by simp [gridEdge]

lemma gridEdge_last (a b : ℝ) (hn : 0 < n) : gridEdge a b n n = b := by
  rw [gridEdge,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  ring

lemma gridEdge_step (a b : ℝ) (n i : ℕ) :
    gridEdge a b n (i+1) = gridEdge a b n i + (b-a)/n := by
  unfold gridEdge
  push_cast
  ring

lemma grid_near (hab : a < b) (i : Fin n)
    (ht : t ∈ Ioo (gridEdge a b n i) (gridEdge a b n (i.val+1))) :
    t ∈ Icc a b ∧ t - (b-a)/n ≤ gridEdge a b n i ∧
      gridEdge a b n (i.val+1) ≤ t + (b-a)/n := by
  have hm := gridEdge_mono hab n
  have hl := hm (Nat.zero_le i.val)
  have hr := hm (show i.val+1 ≤ n from i.isLt)
  rw [gridEdge_zero] at hl
  rw [gridEdge_last _ _ (Nat.zero_lt_of_lt i.isLt)] at hr
  refine ⟨⟨hl.trans ht.1.le,ht.2.le.trans hr⟩,?_⟩
  obtain ⟨h₁,h₂⟩ := ht
  rw [gridEdge_step] at h₂ ⊢
  constructor <;> linarith

lemma grid_cover (_hab : a < b) (hn : 0 < n) (hq : GridQuiet a b n X)
    (ht : t ∈ Icc a b) (hz : Launch X t z) :
    ∃ i : Fin n, t ∈ Ioo (gridEdge a b n i) (gridEdge a b n (i.val+1)) := by
  classical
  have hne (j : ℕ) : t ≠ gridEdge a b n j := fun he => hq j z (he ▸ hz)
  have hlast : t ≤ gridEdge a b n (n-1+1) := by
    rw [Nat.sub_add_cancel hn,gridEdge_last _ _ hn]
    exact ht.2
  have he : ∃ j : ℕ, t ≤ gridEdge a b n (j+1) := ⟨n-1,hlast⟩
  let i := Nat.find he
  have hi : i ≤ n-1 := Nat.find_min' he hlast
  refine ⟨⟨i,by omega⟩,?_,lt_of_le_of_ne (Nat.find_spec he) (hne _)⟩
  change gridEdge a b n i < t
  rcases eq_zero_or_pos i with hh|hh
  · rw [hh,gridEdge_zero]
    exact lt_of_le_of_ne ht.1 (by simpa only [gridEdge_zero] using (hne 0).symm)
  have hu : ¬ t ≤ gridEdge a b n (i-1+1) := Nat.find_min he (show i-1 < i by omega)
  rw [Nat.sub_add_cancel hh] at hu
  exact lt_of_not_ge hu

end TetrominoDeposition.Shells.Interior
