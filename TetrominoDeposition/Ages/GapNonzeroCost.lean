/-
Le Chen. A low flat score with small slope forces a low stationary current. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapStationaryWinner

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace GapRow
universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) {n : ℕ} {A β : ℝ}

include G in
private lemma profile_upper {P : Profile ℝ} {i : ℤ}
    (hb : 0 < β) (hA : β*A ≤ 1/32) (hs : |Y.S n P| ≤ β)
    (hh : P ∉ Y.high n A (1/32)) (hi : |(i:ℝ)| ≤ A*Y.W n) :
    P i ≤ (1/16)*Y.B n := by
  have hd : P i - Y.affine n P i ≤ (1/32)*Y.B n :=
    le_of_not_gt (fun h => hh ⟨i,hi,h⟩)
  have hH : 0 ≤ Y.H n := (G.H_pos (Y.one n)).le
  have ha : Y.affine n P i ≤ (1/32)*Y.B n := by
    refine (le_abs_self _).trans ?_
    rw [affine,abs_mul,abs_mul,abs_of_nonneg hH]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hs hi (abs_nonneg _) hb.le) hH).trans ?_
    rw [← mul_assoc β A,mul_assoc (β*A),Y.WH G n]
    exact mul_le_mul_of_nonneg_right hA (G.B_pos (Y.one n)).le
  linarith only [hd,ha]

include G in
lemma low_flat_cost (n : ℕ) (hb : 0 < β) (hA : β*A ≤ 1/32) :
    X.law.real {ω | X.score 0 (Y.time n) 0 0 ω < Y.time n*X.speed 0 - (1/8)*Y.B n} ≤
      (ν.prod X.law).real {z | ∃ (i : ℤ) (q : ℝ), X.HasScore 0 (Y.time n) 0 i 0 z.2 q ∧
        X.evolve (Y.time n) z.1 z.2 0 = z.1 i + q ∧ A*Y.W n < |(i:ℝ)|} +
      ((ν.prod X.law).real {z | Y.gain n z < -((1/16)*Y.B n)} +
        (ν.real (Y.high n A (1/32)) + ν.real {P | β < |Y.S n P|})) := by
  have hν := G.limit.1
  let F := {ω | X.score 0 (Y.time n) 0 0 ω < Y.time n*X.speed 0 - (1/8)*Y.B n}
  let U := Y.high n A (1/32) ∪ {P | β < |Y.S n P|}
  have hF : (ν.prod X.law).real (univ ×ˢ F) = X.law.real F := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
  have hU : (ν.prod X.law).real (U ×ˢ univ) ≤
      ν.real (Y.high n A (1/32)) + ν.real {P | β < |Y.S n P|} := by
    rw [measureReal_prod_prod,probReal_univ,mul_one]
    exact measureReal_union_le _ _
  refine hF.symm.trans_le (le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add le_rfl hU)))))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hp : ∀ᵐ z ∂ν.prod X.law, z.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae G.limit.2.1
  filter_upwards [hp,Measure.quasiMeasurePreserving_snd.ae G.kernel.1] with z hz hn hf
  obtain ⟨i,q,hq,he⟩ := (evolve_output G.line hn.1 hn.2 (Y.time n) z.1 0).2
  refine or_iff_not_imp_left.mpr fun hfar => or_iff_not_imp_right.mpr fun hbad => ?_
  have hi : |(i:ℝ)| ≤ A*Y.W n := le_of_not_gt fun h => hfar ⟨i,q,hq,he,h⟩
  have hu : z.1 ∉ U := fun h => hbad ⟨h,mem_univ _⟩
  have hs : |Y.S n z.1| ≤ β := le_of_not_gt fun h => hu (.inr h)
  have hpi := Y.profile_upper G hb hA hs (fun h => hu (.inl h)) hi
  have hflat : X.score 0 (Y.time n) 0 0 z.2 < Y.time n*X.speed 0 - (1/8)*Y.B n := hf.2
  change X.evolve (Y.time n) z.1 z.2 0 - z.1 0 - Y.time n*X.speed 0 < -((1/16)*Y.B n)
  rw [he,hz]
  linarith only [hpi,hflat,hq.le_score hn.1 hn.2]

end GapRow

end TetrominoDeposition.Ages.Diagram
