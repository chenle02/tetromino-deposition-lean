/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.OuterBands
public import TetrominoDeposition.Sh.AnchorCylinder.Slack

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

open AnchorPanel

namespace Bands

variable {L R : Weights} {n : Counts} {p q : History}
  {a b c d v h g : ℝ} {I J : Set ℤ}

open LocalPrice
variable {m f : Counts} {T D ρ : ℝ} {S : Scales} {G : ℝ → ℝ} {M : ℕ}

def points (n : Counts) (a T v d h : ℝ) (I : Set ℤ) : Set ℤ :=
  {i | ∃ p, Ready n a T v d h I p ∧ p.site (before (a+T/2)) = i}

lemma third_scale (hs : S.Physical G) (ht : 0 < T) (hb : S.t₀ ≤ T/3)
    (hD : 1 ≤ D) (hρ : 0 < ρ) :
    D*S.W T ≤ 3*D*S.W (T/3) ∧ 2*(ρ/2*S.W (T/3)) ≤ ρ*S.W T ∧
    tolerance 3 M * S.B T ≤ (M:ℝ)^(-(1:ℝ)/2)*S.B (T/3) := by
  have hp : 0 < T/3 := by positivity
  have hl : T/3 ≤ T := by linarith
  have he : T/(T/3) = 3 := by field_simp
  have hw := hs.upperWidth hb hl
  rw [he] at hw
  have hB := (hs.ratios _ _ hb hl).2.2
  rw [he] at hB
  have hB' := (div_le_iff₀ (hs.pos _ hp)).mp hB
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ D by linarith)]
  · linarith only [mul_le_mul_of_nonneg_left (hs.W_mono hp hl) hρ.le]
  calc
    _ ≤ tolerance 3 M * (Real.sqrt 3 * S.B (T/3)) :=
      mul_le_mul_of_nonneg_left hB' (by unfold tolerance; positivity)
    _ = _ := by norm_num [tolerance,← mul_assoc,div_mul_cancel₀]

lemma to_points (ht : 0 < T) (ha : a+T ≤ 0)
    (hs : Splice n m f (a+T/3) (a+T/3+T/3))
    (hl : Covers m (a+T/8) (a+T/8+T/8) v d I L)
    (hr : Covers m (a+3*T/4) (a+3*T/4+T/8) v d I R)
    (hh : h ≤ g) {u w : ℝ} (hw : u ≤ w)
    (hc : Interior.Covered M u (sites n (before a) (after (a+T)) (before (a+T/2))
      (a+T/3) (T/3) g I L R)) : Interior.Covered M w (points n a T v d h I) := by
  obtain ⟨l,hl'⟩ := hc
  refine ⟨l,?_⟩
  rintro i ⟨p,hp,rfl⟩
  obtain ⟨j,hu,hv⟩ := hl' _ ⟨p,eligible ht ha hs hl hr hp hh,rfl⟩
  exact ⟨j,hu,hv.trans (by gcongr)⟩

lemma window_fin (z w : ℝ) : (siteWindow z w).Finite := by
  refine (Set.finite_Icc (⌈z-w⌉ : ℤ) ⌊z+w⌋).subset ?_
  intro i hi
  obtain ⟨hl,hu⟩ := abs_le.mp (show |(i:ℝ)-z| ≤ w from hi)
  exact ⟨Int.ceil_le.mpr (by linarith),Int.le_floor.mpr (by linarith)⟩

lemma mass_meas : Measurable AnchorPanel.mass := by
  apply measurable_from_prod_countable_right
  intro k
  change Measurable (fun f : ℕ → ℝ × Bool × ℤ × ℝ => ∑ j ∈ Finset.range k, (f j).2.2.2)
  exact Finset.measurable_fun_sum _ (fun j _ => (measurable_pi_apply j).snd.snd.snd)

end Bands

end TetrominoDeposition.Sh.AnchorCylinder
