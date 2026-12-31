/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.RegularGrid
public import TetrominoDeposition.Sh.Refill.NestedSizes

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {S : Scales} {d : Data} {r ρ ζ : ℝ}

def mesh (S : Scales) (d : Data) (ρ r : ℝ) : Finset Cut :=
  ((origins d).image fun z => centre S (snapped z) r).filter
    fun a => ∃ o ∈ bulk d.n d.T ρ, centre S o r = a

lemma in_mesh (hd : Regime S ρ ζ d) {o : Cut} (ho : o ∈ bulk d.n d.T ρ) :
    centre S o r ∈ mesh S d ρ r := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨origin o,mem_origins hd ho,?_⟩,o,ho,rfl⟩
  exact congrArg Box.b (same_box (d := d) (S := S) (D := 0) (r := r)
    (to_origin (show origin o = origin o from rfl)).2.2).symm

lemma lattice_space (a b : ℤ) {w : ℝ} (hw : 0 ≤ w)
    (h : (a:ℝ)*w ≠ (b:ℝ)*w) : w ≤ |(a:ℝ)*w - (b:ℝ)*w| := by
  have h' : a ≠ b := fun he => h (by rw [he])
  have hi : 1 ≤ |a-b| := by rw [le_abs];omega
  have hr : 1 ≤ |(a:ℝ)-b| := by exact_mod_cast hi
  rw [← sub_mul,abs_mul,abs_of_nonneg hw]
  exact le_mul_of_one_le_left hw hr

lemma mesh_sep {z y : Cut} (hr : 0 < r) (hw : 0 < S.W r)
    (hz : z ∈ mesh S d ρ r) (hy : y ∈ mesh S d ρ r) (hne : z ≠ y) :
    r/8 ≤ |z.1-y.1| ∨ S.W r ≤ |(z.2:ℝ)-y.2| := by
  obtain ⟨o,_,rfl⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨p,_,rfl⟩ := (Finset.mem_filter.mp hy).2
  by_cases he : (centre S o r).1 = (centre S p r).1
  · right
    have h₂ : (centre S o r).2 ≠ (centre S p r).2 := fun hu => hne (Prod.ext he hu)
    have h : ((centre S o r).2:ℝ) ≠ (centre S p r).2 := by exact_mod_cast h₂
    simp only [centre,Int.cast_mul] at h ⊢
    exact (Int.le_ceil _).trans (lattice_space _ _ (hw.le.trans (Int.le_ceil _)) h)
  · exact .inl (lattice_space _ _ (show 0 ≤ r/8 by positivity) he)

lemma scale_gap (H : ℝ) : ∃ k : ℕ, 0 < k ∧ ∀ i j : ℕ, i+k ≤ j → H * radius i ≤ radius j := by
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).eventually_gt_atTop H).exists
  refine ⟨k+1,by omega,fun i j hij => ?_⟩
  calc _ ≤ (2:ℝ)^k * radius i := mul_le_mul_of_nonneg_right hk.le (Variables.radius_pos _).le
       _ = radius (k+i) := (pow_add _ _ _).symm
       _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega : k+i ≤ j)

end TetrominoDeposition.Sh.Refill
