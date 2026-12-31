/-
Le Chen. A uniform upper tail for one sum of clock tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Compare
public import TetrominoDeposition.Shells.Diameter.Concentration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

abbrev size (F : Frame) : ℝ := 8*(F.m:ℝ)*F.R/F.W

lemma Ready.size_le (hF : F.Ready) : (F.tests.card:ℝ) ≤ F.size :=
  trials_card F.m hF.W_pos hF.wide

lemma Ready.size_pos (hF : F.Ready) : 0 < F.size := by
  have hm : (0:ℝ) < F.m := Nat.cast_pos.mpr hF.one
  have hR := (mul_pos zero_lt_two hF.W_pos).trans_le hF.wide
  exact div_pos (mul_pos (mul_pos (by norm_num) hm) hR) hF.W_pos

lemma Ready.trial_tail (hF : F.Ready) (hN : 0 < N) (hd : 2*d < (N:ℝ))
    (j : ℤ) (E : ℕ × ℤ → Set AxisZ)
    (he : ∀ i, MeasurableSet (E i))
    (hl : ∀ i, (F.region d j i).Local (fun X => X ∈ E i))
    {t : ℝ} (ht : 0 < t) :
    D.μ.real {X | t ≤ ∑ i ∈ F.tests, centered D.μ (E i) X} ≤
      N * Real.exp (-(t^2/(2*N^2*F.size))) := by
  refine concentration D.clocks F.tests (F.region d j) E N (colourTrial N hN) hN
    (fun i _ => lt_add_of_pos_right _ hF.duration) (fun i _ => he i)
    (fun i _ => hl i) ?_ ht hF.size_pos hF.size_le
  exact fun _ _ _ _ hne he => trial_apart hF.W_pos hF.duration hd hN hne he

end Frame

end TetrominoDeposition.Shells.Diameter
