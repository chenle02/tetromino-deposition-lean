/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Integer
translation preserves bar rewards and the joint event in the list of prices. Adapted from
Shells, Interior.SpatialPath, SpatialPrices and SpatialLayers.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofWide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

lemma shift_reward (d : ℤ) (p : History) : (shiftPath d p).barPay = p.barPay := by
  have he : Bar.actionReward ∘ shiftDecision d = Bar.actionReward := by
    funext u
    cases u with
    | mk post tag move => cases tag <;> rfl
  simp only [History.barPay, Sh.Upright.pay, Bar.historyReward,shiftPath,List.map_map,he]

section SpatialPrices

variable {X : AxisZ} {p : History} {m : ℕ} {ends : Fin m → ℤ × ℤ}
  {r : Fin m → ℝ} {a t d s : ℝ}

lemma shift_scores (n : ℤ)
    (h : Scores (slab a t X) (Pairs ends r) p s) :
    Scores (slab a t (shiftAxis n X)) (Pairs (shiftEnds n ends) r) (shiftPath n p) s := by
  obtain ⟨hp,u,⟨i,he,hi⟩,rfl⟩ := h
  exact ⟨(shift_across n).mpr hp,u,⟨i,by rw [shiftEnds,he,shift_finish]; rfl,hi⟩,
    by rw [shift_reward]⟩

lemma shift_maximum (n : ℤ)
    (h : Maximum (slab a t X) (Pairs ends r) ↑s) :
    Maximum (slab a t (shiftAxis n X)) (Pairs (shiftEnds n ends) r) ↑s := by
  obtain ⟨⟨p,hp⟩,hh⟩ := maximum_iff.mp h
  refine maximum_iff.mpr ⟨⟨_,shift_scores n hp⟩,fun q v hq => ?_⟩
  have hs := shift_scores (-n) hq
  rw [shift_inverse,shift_ends_undo] at hs
  exact hh _ _ hs

lemma shift_contender (n : ℤ)
    (h : Contender (slab a t X) (Pairs ends r) d p) :
    Contender (slab a t (shiftAxis n X)) (Pairs (shiftEnds n ends) r) d (shiftPath n p) := by
  obtain ⟨_,⟨_,_,hm,hs,rfl⟩,hd⟩ := h
  exact ⟨_,⟨_,_,shift_maximum n hm,shift_scores n hs,rfl⟩,hd⟩

lemma shift_wide (n : ℤ) {w : ℝ} (h : Wide a t d w (.pairs ends) r X) :
    Wide a t d w (.pairs (shiftEnds n ends)) r (shiftAxis n X) := by
  obtain ⟨c,p,q,hp,hq,hu,hv,hc⟩ := h
  exact ⟨c,_,_,shift_contender n hp,shift_contender n hq,hu,hv,by rwa [shift_distance]⟩

end SpatialPrices

open Graphical (Clocks Counts)
universe u
variable {V : Type u} [MeasurableSpace V] {P : Measure V} [IsProbabilityMeasure P]
  {N : V → Counts}

variable {Ω : Type*} [MeasurableSpace Ω] {K : ℝ}

lemma centered_layers (D : Data Ω) (hs : SpatialLaw D.μ) (hn : Clocks P N)
    (heq : D.μ = BarBand.law P N) (h : Sh.Upright.Priced.PairLayers.{u} D.S) (hK : 1 ≤ K) :
    CenteredLayers D.μ D.S K := by
  intro ρ δ hρ hδ
  filter_upwards [h K hK ρ δ hρ hδ] with M hM
  filter_upwards [hM] with T hT
  intro a y m ends he
  let b := (M:ℝ)^(-(1:ℝ)/2)*D.B T
  let w := ρ*D.W T
  let l := Layout.pairs (shiftEnds y ends)
  have hf : l.fits 0 (K*D.W T) := by
    intro j
    simpa only [shiftEnds,Int.cast_sub,siteWindow,mem_ofPred_eq] using he j
  have hu : Uniform D.μ δ (Wide a T b w l) := by
    rw [heq,wide_eq]
    exact hT a m _ hf V P N hn
  refine D.uniform (wide_joint _ _ _ _ _) hδ.le fun r => ?_
  obtain ⟨A,ha,_⟩ := local_wide a T b w l r
  have hm := (hs y).measurable ha.1
  have hb : D.μ.real (shiftAxis y ⁻¹' A) ≤ δ := by
    rw [measureReal_def,(hs y).measure_preimage ha.1.nullMeasurableSet]
    exact uniform_reads D hu ha
  rw [D.transport hm] at hb
  refine le_trans ?_ hb
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hx
  exact (ha.2 _ (shift_regular hω.1 y)).mpr (shift_wide y hx)

end TetrominoDeposition.Shells.Interior.BarIn
