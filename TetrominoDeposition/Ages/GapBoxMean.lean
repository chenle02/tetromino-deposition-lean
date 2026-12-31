/-
Le Chen. A flat mean deficit persists for the maximum over a small box. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapBoxMeanProfile
public import TetrominoDeposition.Ages.GapSteer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma box_mean (G : X.GapSetup ν cap) {c : ℝ} (hc : 0 < c) :
    ∃ ρ ∈ Ioc (0:ℝ) 1, ∀ᶠ t : ℝ in atTop,
      X.mean t 0 ≤ t*X.speed 0 - c*X.envelope 0 (1/8) t →
      ∀ (F : Finset ℤ) (hF : F.Nonempty),
      (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ ρ*X.width 0 (1/8) cap t) →
      (∫ ω, F.sup' hF (fun i => X.score 0 t 0 i ω) ∂X.law) ≤
        t*X.speed 0 - c/2*X.envelope 0 (1/8) t := by
  have hq : 0 < c/4 := by positivity
  obtain ⟨r,hr,hs⟩ := G.small_rise hq
  let ρ := min r (c/4/G.D)
  have hρ : ρ ≤ r := min_le_left _ _
  have hρD : ρ*G.D ≤ c/4 := (le_div_iff₀ G.hD).mp (min_le_right _ _)
  refine ⟨ρ,⟨lt_min hr.1 (div_pos hq G.hD),hρ.trans hr.2⟩,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hs] with t ht hrise
  intro hm F hF hw
  let a := F.min' hF
  let b := F.max' hF
  let n := (b-a).toNat
  have ha : a ∈ F := F.min'_mem hF
  have hb : b ∈ F := F.max'_mem hF
  have hab : a ≤ b := F.min'_le _ hb
  have hn : (n:ℝ) ≤ ρ*X.width 0 (1/8) cap t := by
    rw [← Int.cast_natCast,show (n:ℤ) = b-a from Int.toNat_of_nonneg (sub_nonneg.mpr hab),
      Int.cast_sub]
    exact hw b hb a ha
  let E := F.image (fun i => i-a)
  have hE : E.Nonempty := hF.image _
  have hr' := hrise E hE (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hai : a ≤ i := F.min'_le _ hi
    rw [Int.cast_sub,abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hai))]
    exact (hw i hi a ha).trans (mul_le_mul_of_nonneg_right hρ (G.W_pos ht).le))
  have hv : n*(G.D*X.slope 0 (1/8) cap t) ≤ c/4*X.envelope 0 (1/8) t := by
    refine (mul_le_mul_of_nonneg_right hn (mul_nonneg G.hD.le (G.H_pos ht).le)).trans ?_
    rw [← G.WH ht]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hρD
      (mul_nonneg (G.W_pos ht).le (G.H_pos ht).le))
  refine (G.box_compare ht a n hF hE ?_).trans ?_
  · intro i hi
    have hib : i ≤ b := F.le_max' _ hi
    exact ⟨F.min'_le _ hi,by omega,Finset.mem_image_of_mem _ hi⟩
  linarith only [hm,hr',hv]

end TetrominoDeposition.Ages.Diagram.GapSetup
