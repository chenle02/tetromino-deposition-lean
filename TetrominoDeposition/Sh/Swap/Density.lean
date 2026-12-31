/- Le Chen. J1–J3. J2. Transport the strip changes without altering their density constant. -/
module

public import TetrominoDeposition.Sh.Swap.First
public import TetrominoDeposition.Mix.PathSumCount
public import TetrominoDeposition.Cell.Uncoloured
public import TetrominoDeposition.Exchange.Radii.Trust
public import TetrominoDeposition.Exchange.Radii.Parity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Space

variable {M : Space}

open Shells.Fresh

/-- The law of the half axis puts all departures in the true stream.
Testing the other stream at integer times suffices by monotonicity. -/
lemma reads (hM : M.Law) : Reads 1 M.μ counts (fun _ => full) := by
  have hm := hM.1
  have hc : MarkedClocks 1 M.μ counts (fun _ => full) := Mix.plain_clocks hM.2.1
  refine ⟨hc,hM.2.2.1,?_⟩
  let f := Cell.stored counts (fun _ => full)
  let Q := M.μ.map f
  have hQ : IsProbabilityMeasure Q :=
    Measure.isProbabilityMeasure_map_iff (Cell.stored_meas hc).aemeasurable |>.mpr hm
  have e : MeasurePreserving (fun X : Clock => X.1.2) M.μ Q :=
    measurePreserving_snd.comp (show MeasurePreserving Subtype.val M.μ (Q.prod Q) from
      ⟨measurable_subtypeVal,hM.2.2.1⟩)
  have zero (n : Counts) (i : ℤ) (t : Time) : Cell.fieldOf n full (i,false) t = 0 := by
    simp [Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,Cell.hits,full]
  have hx : ∀ᵐ X ∂M.μ, ∀ i : ℤ, ∀ l : ℕ, X.1.2 (i,false) l = 0 := by
    suffices h : ∀ᵐ w ∂Q, ∀ i : ℤ, ∀ l : ℕ, w (i,false) l = 0 from
      e.quasiMeasurePreserving.ae h
    have hu : MeasurableSet {w : Cell.RecordZ | ∀ i : ℤ, ∀ l : ℕ, w (i,false) l = 0} :=
      test_forall fun i => test_forall fun l => measurableSet_eq_fun
        ((measurable_pi_apply (l : Time)).comp (measurable_pi_apply (i,false))) measurable_const
    exact (ae_map_iff (Cell.stored_meas hc).aemeasurable hu).mpr
      (ae_of_all _ fun X i l => by
        change ((Cell.fieldOf (counts X) full (i,false) l : ℕ) : ℤ) = 0
        rw [zero]; rfl)
  filter_upwards [hx] with X hX
  funext p t
  have ch := Match.half_channel (regular_iff.mp X.2).2 p
  have hn : 0 ≤ X.1.2 p t := ch.zero.symm.trans_le (ch.mono bot_le)
  change X.1.2 p t = (Cell.fieldOf (counts X) full p t : ℤ)
  rcases p with ⟨i,_|_⟩
  · rw [zero,Nat.cast_zero]
    exact le_antisymm ((ch.mono (Nat.le_ceil t)).trans_eq (hX i _)) hn
  have he : Cell.fieldOf (counts X) full (i,true) t = counts X i t :=
    congrFun (congrFun (Cell.uncolour_true (counts X)) i) t
  rw [he]
  exact (Int.toNat_of_nonneg hn).symm

lemma back_law (hM : M.Law) (T : ℝ) (o : Cut × Cut) :
    MeasurePreserving (Radii.back M.translates T o) M.fresh M.fresh := by
  have hm := hM.1
  obtain ⟨C',-,hC',hl⟩ := Shells.axisShift.{0}
  have h (a : ℝ) (d : ℤ) :
      MeasurePreserving (C' a d) (M.μ.map Subtype.val) (M.μ.map Subtype.val) := by
    rw [(reads hM).law]
    exact (hl 1 Clock M.μ counts (fun _ => full) (reads hM).clocks a d).1
  exact (Radii.shift_law M.translates hC' hM.2.2.2.1 _ _ (h _ _)).prod
    (Radii.shift_law M.translates hC' hM.2.2.2.1 _ _ (h _ _))

end Space

namespace Trial

variable {t : Trial} {j : ℕ} {R : Type} [MeasurableSpace R]
  {κ : Measure R} {c : Changes R} {C : ℝ}

lemma change_meas (hM : t.M.Law) (h : Measurable (uncurry (c j))) :
    Measurable (uncurry (t.change c j)) :=
  Radii.moved_meas (Radii.lens_meas t.M.translates hM.2.2.2.1)
    (Radii.back_meas t.M.translates hM.2.2.2.1) h

lemma change_law [IsProbabilityMeasure κ] (hM : t.M.Law)
    (hc : ChangesAt t.B t.M t.n κ c C) (hj : j ∈ t.indices) (τ : Measure (Cut × Cut)) :
    ((τ.prod t.M.fresh).prod κ).map (uncurry (t.change c j)) ≤
      ENNReal.ofReal C • τ.prod t.M.fresh := by
  have hm := hM.1
  have hn : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  obtain ⟨⟨_,H⟩,hb⟩ := hc j hj
  exact Radii.moved_law (Radii.lens_meas t.M.translates hM.2.2.2.1)
    (Radii.back_meas t.M.translates hM.2.2.2.1) H.meas
    (Radii.lens_law (Space.reads hM) t.M.translates hM.2.2.2.1)
    (Space.back_law hM t.T) hb

lemma density [IsProbabilityMeasure κ] (hM : t.M.Law)
    (hc : ChangesAt t.B t.M t.n κ c C) (o : Cut × Cut) (hj : j ∈ t.indices) :
    ((t.M.fixed o).prod κ).map (uncurry (t.change c j)) ≤ ENNReal.ofReal C • t.M.fixed o :=
  change_law hM hc hj (Measure.dirac o)

end Trial

end TetrominoDeposition.Sh.Swap
