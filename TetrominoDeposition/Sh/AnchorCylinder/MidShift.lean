/- Le Chen. Square V.3. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.MidRead
public import TetrominoDeposition.Shells.Interior.SepHits

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace Midpoint
open Interior hiding grid
open Shells.Diameter (grid grid_mem grid_card)

variable {a t r b W h : ℝ} {z i j : ℤ} {n : Counts}

lemma shift_mem (hn : good n) (hs : good (shift j n)) (hj : |(j:ℝ)| ≤ W)
    (hi : i ∈ seen a t z r b (shift j n)) :
    i+j ∈ seen a t z (r+W) b n := by
  obtain ⟨p,⟨⟨hp,ho⟩,hx,hy⟩,he⟩ := (mem_seen hs).mp hi
  refine (mem_seen hn).mpr ⟨shiftPath (-j) p,⟨⟨?_,?_⟩,sep_widen hj hx,?_⟩,?_⟩
  · have hu := (shift_across (-j)).mpr hp
    change (shiftPath (-j) p).Across (shiftAxis (-j) (shiftAxis j (axis n))) _ _ _ at hu
    rwa [shift_inverse] at hu
  · intro q hq h₁ h₂
    have hu : path (shift j n) (before a) (after (a+t)) (shiftPath j q) :=
      (shift_across j).mpr hq
    have hf := ho _ hu (by simp [shiftPath] at h₁ ⊢; omega)
      (by rw [shift_finish] at h₂ ⊢; omega)
    simpa [pay,shiftPath] using hf
  · rw [shift_finish]
    exact sep_widen hj hy
  · rw [shift_site,he,sub_neg_eq_add]

def hit (a t : ℝ) (z : ℤ) (r b h : ℝ) (x : ℤ) (n : Counts) :=
  ∃ i ∈ seen a t z r b n, |(i:ℝ)-x| ≤ 2*h

lemma hit_meas (a t : ℝ) (z : ℤ) (r b h : ℝ) (x : ℤ) :
    MeasurableSet {n | hit a t z r b h x n} :=
  test_exists fun i => (seen_meas a t z r b i).inter (test_const _)

/-- Adapted from Shells.Interior.sep_count. A shift hitting the fixed
interval places a midpoint in the expanded endpoint window. -/
lemma count {M : ℕ} (hh : 1 ≤ h) (hn : good n) (hs : ∀ j, good (shift j n))
    (hc : Covered M h (seen a t z (r+W) b n)) (x : ℤ) (I : Finset ℤ)
    (hi : I ⊆ grid W) (he : ∀ j ∈ I, hit a t z r b h x (shift j n)) :
    (I.card : ℝ) ≤ M*(9*h) := by
  obtain ⟨L,hL⟩ := hc
  let A (q : Fin M) := (grid (3*h)).image (fun u => u+L q-x)
  have hs : I ⊆ Finset.univ.biUnion A := by
    intro j hj
    obtain ⟨i,hi',hnear⟩ := he j hj
    obtain ⟨q,hl,hr⟩ := hL _ (shift_mem hn (hs j) (grid_mem.mp (hi hj)) hi')
    refine Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨j+x-L q,grid_mem.mpr ?_,by omega⟩⟩
    rw [Int.cast_add] at hl hr
    obtain ⟨hnl,hnr⟩ := abs_le.mp hnear
    rw [Int.cast_sub,Int.cast_add,abs_le]
    constructor <;> linarith
  have hb : I.card ≤ M*(grid (3*h)).card := by
    refine (Finset.card_le_card hs).trans ((Finset.card_biUnion_le).trans ?_)
    exact (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul])
  have hu : ((grid (3*h)).card : ℝ) ≤ 9*h := by
    linarith only [grid_card (show 1 ≤ 3*h by linarith)]
  exact (Nat.cast_le.mpr hb).trans (by rw [Nat.cast_mul]; gcongr)

open Shells.Diameter (tally_cap)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

/-- Average all translated tests on the original sample. Only on a good
realization with the wider cover do we charge the smaller count. -/
lemma single (hn : Clocks P N) {k : ℕ} (hw : 0 < W) (hh : 1 ≤ h*W) (x : ℤ) :
    P.real {ω | hit a t z r b (h*W) x (N ω)} ≤
      k*(9*h) + P.real {ω | ¬ Covered k (h*W) (seen a t z (r+W) b (N ω))} := by
  let I := grid W
  let E := {n | hit a t z r b (h*W) x n}
  let Y := fun j => {ω | shift j (N ω) ∈ E}
  have he : MeasurableSet E := hit_meas _ _ _ _ _ _ _
  have hm (j) : MeasurableSet (Y j) := (shift_clocks hn j).1 he
  have hv (j) : P.real (Y j) = P.real (N ⁻¹' E) := by
    change P.real ((fun ω => shift j (N ω)) ⁻¹' E) = _
    unfold Measure.real
    rw [← Measure.map_apply (shift_clocks hn j).1 he,(shift_same hn j).map_eq,
      Measure.map_apply hn.1 he]
  let f := fun ω => ∑ j ∈ I, (Y j).indicator (fun _ => (1:ℝ)) ω
  have hi (j) (_ : j ∈ I) : Integrable ((Y j).indicator (fun _ => (1:ℝ))) P :=
    (integrable_const _).indicator (hm j)
  have hint : Integrable f P := integrable_finsetSum _ hi
  have hval : (∫ ω, f ω ∂P) = I.card * P.real (N ⁻¹' E) := by
    unfold f
    rw [integral_finsetSum _ hi]
    refine (Finset.sum_congr rfl (g := fun _ => P.real (N ⁻¹' E)) ?_).trans ?_
    · intro j _
      exact (integral_indicator_one (hm j)).trans (hv j)
    rw [Finset.sum_const,nsmul_eq_mul]
  have hf (ω) : f ω = ((I.filter fun j => ω ∈ Y j).card : ℝ) := by
    simp only [f,indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hall (ω) : f ω ≤ (I.card:ℝ) := by
    rw [hf]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hc : ∀ᵐ ω ∂P, ω ∉ {w | ¬ Covered k (h*W) (seen a t z (r+W) b (N w))} →
      f ω ≤ k*(9*(h*W)) := by
    filter_upwards [(depth_and_good hn).2,ae_all_iff.mpr
      fun j => (depth_and_good (shift_clocks hn j)).2] with ω hgood hshift hout
    rw [hf]
    exact count hh hgood hshift (not_not.mp hout) x _ (Finset.filter_subset _ _)
      (fun _ hj => (Finset.mem_filter.mp hj).2)
  have hpos := zero_lt_one.trans_le hh
  have hu := tally_cap univ _ (by positivity) (Nat.cast_nonneg _) hint hall hc
  rw [setIntegral_univ,probReal_univ,mul_one,hval] at hu
  have hl : W ≤ (I.card:ℝ) := sep_grid_lower hw
  have hp : 0 < h := pos_of_mul_pos_left hpos hw.le
  change P.real (N ⁻¹' E) ≤ _
  apply le_of_mul_le_mul_left _ (hw.trans_le hl)
  linarith only [hu,mul_le_mul_of_nonneg_left hl (show 0 ≤ (k:ℝ)*(9*h) by positivity)]

end Midpoint
end TetrominoDeposition.Sh.AnchorCylinder
