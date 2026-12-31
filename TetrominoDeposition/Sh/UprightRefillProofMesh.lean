/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. The integer coordinates of the mesh used by the
nested count. Scale gap from Sh.Refill.Mesh. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofNestedSizes
public import TetrominoDeposition.Sh.UprightRefillProofRegularGrid
public import TetrominoDeposition.Sh.UprightRefillProofSize
public import TetrominoDeposition.Exchange.OptionsModelCountTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
variable {S : Scales} {d : Data} {ρ ζ r : ℝ}

abbrev Index := ℤ × ℤ

def coord (S : Scales) (o : Cut) (r : ℝ) : Index :=
  (⌊(⌊o.1⌋:ℝ)/(r/8) + 1/2⌋,⌊(o.2:ℝ)/⌈S.W r⌉ + 1/2⌋)

def location (S : Scales) (r : ℝ) (a : Index) : Cut :=
  (gridTime r a,gridSite S r a)

def mesh (S : Scales) (d : Data) (ρ r : ℝ) : Finset Index :=
  ((origins d).image fun z => coord S (snapped z) r).filter
    fun a => ∃ o ∈ bulk d.n d.H ρ, coord S o r = a

lemma in_mesh (hd : Regime S ρ ζ d) {o : Cut} (ho : o ∈ bulk d.n d.H ρ) :
    coord S o r ∈ mesh S d ρ r := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨origin o,mem_origins hd ho,?_⟩,o,ho,rfl⟩
  simp [coord,snapped,origin]

lemma scale_gap (H : ℝ) : ∃ k : ℕ, 0 < k ∧ ∀ i j : ℕ, i+k ≤ j → H * radius i ≤ radius j := by
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).eventually_gt_atTop H).exists
  refine ⟨k+1,by omega,fun i j hij => ?_⟩
  calc _ ≤ (2:ℝ)^k * radius i := mul_le_mul_of_nonneg_right hk.le (Variables.radius_pos _).le
       _ = radius (k+i) := (pow_add _ _ _).symm
       _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega : k+i ≤ j)

def Room (S : Scales) (d : Data) (ρ t : ℝ) : Prop :=
  ∀ j ∈ scales ρ d.n, t ≤ radius j ∧ S.t₀ ≤ radius j ∧
    ∀ a ∈ mesh S d ρ (radius j), Count.Room d.H (6*radius j) (countCentre S (radius j) a)

lemma mesh_room {g : ℝ → ℝ} (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2)) (t : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → Regime S ρ ζ d → Room S d ρ t := by
  filter_upwards [prepare (ζ := ζ) hs hρ 1,(tendsto_rpow_atTop
      (show 0 < 1-ρ/2 by linarith [hρ.2])).eventually_ge_atTop (max t S.t₀)]
    with n h h' d he hd j hj
  subst n
  have hl := ((Variables.mem_indices (d := 1-ρ/2) (e := 1-ρ/4)
    (by linarith [hρ.2]) (by linarith [hρ.1]) hd.1.1 j).mp hj).1
  obtain ⟨ht,ht'⟩ := max_le_iff.mp (h'.trans hl)
  refine ⟨ht,ht',fun a ha => ?_⟩
  obtain ⟨o,ho,rfl⟩ := (Finset.mem_filter.mp ha).2
  have hf := h d rfl hd o ho j hj
  have hx := abs_le.mp (distances o hf.radius hf.width).1
  let u := (centre S o (radius j)).1
  have hu : (countCentre S (radius j) (coord S o (radius j))).1 = u-3*radius j := rfl
  change -(radius j/8) ≤ o.1-u ∧ o.1-u ≤ radius j/8 at hx
  constructor
  · exact mul_pos (by norm_num) (Variables.radius_pos j)
  · rw [hu];linarith [hf.start,hf.radius]
  · rw [hu];linarith [hf.stop,hf.radius]

end TetrominoDeposition.Sh.Upright.Refill
