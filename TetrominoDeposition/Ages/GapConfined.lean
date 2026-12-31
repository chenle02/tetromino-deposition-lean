/-
Le Chen. Amplification by confined copies with the desired endpoint order. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedCopies
public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

open Confined
universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a t W b p : ℝ}

lemma gap_confined_at (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hW : 1 ≤ W) (hp : p ≤ X.law.real
      (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false)) (n : ℕ) (pos : Bool) :
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ (5*n+1)*W ∧ |(y:ℝ)| ≤ (5*n+1)*W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore a t 0 x y ω q ∧ b ≤ q}ᶜ ≤
      (1-p/2)^n := by
  refine le_trans ?_ ((all_fail h hk ha ht hW b n pos).le.trans
    (pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one)
      (sub_le_sub_left (signed_lower hp pos) _) _))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω
  intro hnone
  refine mem_iInter.mpr fun i hi => hnone ?_
  obtain ⟨x,y,hx,hy,hs,cs,k,hw,_,hq⟩ :=
    (trial_iff hω.1.1 a t W b pos (center W i)).mp hi
  refine ⟨x+center W i,y+center W i,center_bound hW i hx,center_bound hW i hy,?_,?_⟩
  · cases pos <;> simpa using hs
  have hle := best_weight (b:=marks (X.B ω)) (x:=x+center W i) (y:=y+center W i)
    (q:=k) hω.1 (X.slab a t).property ⟨cs,hw⟩
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hle))
  rw [← hm,WithBot.coe_le_coe] at hle
  refine ⟨_,⟨m,hm.symm,rfl⟩,?_⟩
  rw [zero_mul,add_zero]
  exact hq.trans (sub_le_sub (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hle) X.d_pos.le)
    le_rfl)

lemma gap_confined (h : LineInput.{v}) (hk : X.KernelInput) (ht : 0 ≤ t)
    (hW : 1 ≤ W) (hp : p ≤ X.law.real
      (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false)) (n : ℕ) (pos : Bool) :
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ (5*n+1)*W ∧ |(y:ℝ)| ≤ (5*n+1)*W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore 0 t 0 x y ω q ∧ b ≤ q}ᶜ ≤
      (1-p/2)^n :=
  gap_confined_at h hk le_rfl ht hW hp n pos

end TetrominoDeposition.Ages.Diagram
