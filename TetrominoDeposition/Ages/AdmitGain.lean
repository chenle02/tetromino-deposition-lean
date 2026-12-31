/-
Le Chen. An upper probability bound for the two neighbouring scores. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.AdmitMoments
public import TetrominoDeposition.Ages.SlabSuffix
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C M u r D w l η H : ℝ}

lemma admit_gain (hk : X.KernelInput) (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hm : X.LocalMoments M u r D w) (hr : 0 ≤ r) (hl : l ∈ Ioc 0 1)
    (hd : r*X.curvature u l ≤ D) (hH : 0 < H) (hη : 4*D ≤ H*η) :
    X.law.real {ω | H < X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω -
      2*r*X.speed u} ≤ η := by
  have hp : |u+l| ≤ a+1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,hl.1,hl.2]
  have hn : |u-l| ≤ a+1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,hl.1,hl.2]
  obtain ⟨ip,hp',_⟩ := (hs.1 _ hp).1 r hr
  obtain ⟨im,hm',_⟩ := (hs.1 _ hn).1 r hr
  let Y := fun ω => X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω -
    2*r*X.speed u + 2*X.shortfall u r ω
  have ia : Integrable (fun ω => X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω) X.law :=
    ip.add im
  have ib : Integrable (fun ω => X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω -
      2*r*X.speed u) X.law := ia.sub (integrable_const _)
  have hi : Integrable Y X.law := ib.add (hm.2.1.const_mul 2)
  have hy : 0 ≤ᵐ[X.law] Y := by
    filter_upwards [hk.1] with ω hω
    change 0 ≤ Y ω
    unfold Y shortfall
    linarith only [score_midpoint hω.1 hω.2 0 r u l 0,
      le_max_left (r*X.speed u - X.score 0 r u 0 ω) 0]
  have hmean : (∫ ω, Y ω ∂X.law) ≤ 4*D := by
    unfold Y
    rw [integral_add ib (hm.2.1.const_mul 2),
      integral_sub ia (integrable_const _),integral_add ip im,integral_const,
      probReal_univ,one_smul,integral_const_mul]
    unfold curvature at hd
    unfold mean at hp' hm'
    linarith only [hp',hm',hd,hm.2.2.1]
  apply le_of_mul_le_mul_left _ hH
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg hy hi H).trans (hmean.trans hη))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hH.le
  intro ω hω
  exact le_trans (le_of_lt hω)
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_max_right _ _)))

end Diagram

end TetrominoDeposition.Ages
