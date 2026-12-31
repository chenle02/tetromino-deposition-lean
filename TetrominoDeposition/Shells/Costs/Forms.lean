/-
Le Chen. The two forms of the cost comparison used later, from the estimate on a general
slab. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CostsTarget
public import TetrominoDeposition.Shells.ClockLaw.Separate
public import TetrominoDeposition.Shells.ClockLaw.Insert
public import TetrominoDeposition.Shells.AxisShift.Quiet
public import TetrominoDeposition.Shells.Variables.Restrictions
public import TetrominoDeposition.Shells.Variables.Slab

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Costs

open Cell (AxisZ RecordZ)
open Graphical (Counts)
open Variables (Scales Band crop side inner outer span left right)

universe u

variable {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}

/-- Any slab and any centre: drop the event and its measurability. -/
theorem SlabCosts.interior (hm : MarkedClocks α P N M) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v)
    (h : SlabCosts (P.prod P) (Prod.map (Cell.stored N M) (Cell.stored N M)) S v) :
    Interior.Costs (P.prod P) (Prod.map (Cell.stored N M) (Cell.stored N M)) S v := by
  obtain ⟨B₀,hB,h⟩ := h
  refine ⟨B₀,hB,fun ε hε => ?_⟩
  obtain ⟨F,C,k,hF,hC,hk,h⟩ := h ε hε
  refine ⟨F,C,k,hF,hC,hk,fun T hT a y u hu => ?_⟩
  obtain ⟨A,-,-,hp,hA⟩ := h T (hS.t₀_ge.trans hT) a y u hu
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hp
  filter_upwards [AxisShift.quiet_pair hm a,AxisShift.quiet_pair hm (a+T)] with w h₁ h₂ hw hn
  exact hw (hA _ h₁.1 (fun z => ⟨h₁.2 z,h₂.2 z⟩) hn)

/-- Put the increments of one band back at their place on the axis. -/
def place (I : Band) (x : RecordZ) : AxisZ :=
  let y : RecordZ := fun p t => x p (t-(inner I).toNNReal)
  if I.1 then (y,fun _ _ => 0) else (fun _ _ => 0,y)

lemma place_meas (I : Band) : Measurable (place I) := by
  unfold place
  cases I.1 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

def slabOf (I : Band) : Diameter.Region := ⟨left I,left I+span I,univ⟩

lemma right_eq (I : Band) : left I+span I = right I := by
  unfold left right outer
  split_ifs <;> ring

lemma one_le_span (I : Band) : 1 ≤ span I :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma place_crop (I : Band) (X : AxisZ) :
    place I (crop I (side I.1 X)) = Fresh.restrict (slabOf I) X := by
  have h₀ := Variables.inner_nonneg I
  have h₁ := Variables.span_pos I
  have hle : (inner I).toNNReal ≤ (outer I).toNNReal := by
    rw [Variables.outer_nn]; exact le_self_add
  have key : ∀ (x : RecordZ) (p : Cell.Tag) (t : Graphical.Time),
      crop I x p (t-(inner I).toNNReal) =
        x p (min t (outer I).toNNReal)-x p (min t (inner I).toNNReal) := fun x p t => by
    rw [Variables.outer_nn]
    rcases le_total t (inner I).toNNReal with h | h
    · rw [crop,tsub_eq_zero_of_le h,min_eq_left h,min_eq_left (h.trans le_self_add)]
      simp
    · rw [crop,min_eq_right h]
      congr 2
      rw [← min_add_add_left,add_tsub_cancel_of_le h]
  have hz : ∀ r : ℝ, r ≤ 0 → r.toNNReal = 0 := fun _ => Real.toNNReal_of_nonpos
  have ho : 0 ≤ outer I := add_nonneg h₀ h₁.le
  unfold place Fresh.restrict
  rw [show (slabOf I).hi = right I from right_eq I,show (slabOf I).lo = left I from rfl]
  have hf : ∀ r : ℝ, Fresh.face (slabOf I) r = fun _ => r.toNNReal := fun r => by
    funext p; simp [Fresh.face,slabOf]
  simp only [hf]
  cases hi : I.1
  · simp only [left,right,hi,Bool.false_eq_true,ite_false,neg_neg,side,
      hz _ (neg_nonpos.mpr ho),hz _ (neg_nonpos.mpr h₀)]
    refine Prod.ext ?_ ?_
    · funext p t
      dsimp only
      rw [Fresh.thin_apply (fun _ => le_rfl)]; simp
    · funext p t
      dsimp only
      rw [Fresh.thin_apply (fun _ => hle)]; exact key _ _ _
  · simp only [left,right,hi,ite_true,side,
      hz _ (neg_nonpos.mpr ho),hz _ (neg_nonpos.mpr h₀)]
    refine Prod.ext ?_ ?_
    · funext p t
      dsimp only
      rw [Fresh.thin_apply (fun _ => hle)]; exact key _ _ _
    · funext p t
      dsimp only
      rw [Fresh.thin_apply (fun _ => le_rfl)]; simp

/-- On a regular axis with quiet faces a local event is read from one half. -/
lemma read_place {I : Band} {A : Set AxisZ} (hA : (slabOf I).Local fun X => X ∈ A)
    {X : AxisZ} (hX : RegularAxis X) (hc : Variables.Clear I X) :
    place I (crop I (side I.1 X)) ∈ A ↔ X ∈ A := by
  rw [place_crop]
  refine iff_of_eq (Fresh.restrict_local (lt_add_of_pos_right _ (Variables.span_pos I)) hA hX
    (fun p hj => ?_) (fun p hj => ?_))
  · have h₁ : 0 < left I := Real.toNNReal_pos.mp hj.1
    exact (hc p).1 ((Fresh.launch_pos hX h₁ p).mpr hj)
  · have h₁ : 0 < -(slabOf I).hi := Real.toNNReal_pos.mp hj.1
    refine (hc p).2 ?_
    rw [← right_eq I]
    exact (Fresh.launch_nonpos hX (by linarith [h₁] : (slabOf I).hi ≤ 0) p).mpr hj

/-- Dyadic bands and centre zero, with an event read from one stored half. -/
theorem SlabCosts.line (hm : MarkedClocks α P N M) {S : Scales} {v : ℝ → ℝ}
    (h : SlabCosts (P.prod P) (Prod.map (Cell.stored N M) (Cell.stored N M)) S v) :
    Variables.LineCosts (P.map (Cell.stored N M)) S v := by
  obtain ⟨B₀,hB,h⟩ := h
  refine ⟨B₀,hB,fun ε h₀ h₁ => ?_⟩
  obtain ⟨F,C,k,hF,hC,hk,h⟩ := h ε ⟨h₀,h₁⟩
  refine ⟨F,hF,C,k,hC,hk,fun I u hu => ?_⟩
  obtain ⟨A,mA,lA,hp,hA⟩ := h (span I) (one_le_span I) (left I) 0 u hu
  have ms := Cell.stored_meas hm
  have mE : MeasurableSet {x : RecordZ | place I (crop I x) ∉ A} :=
    (((place_meas I).comp (Variables.crop_meas I)) mA).compl
  refine ⟨{x | place I x ∈ A},place_meas I mA,?_,fun X hX hc hx => ?_⟩
  · change (P.map (Cell.stored N M)).real {x | place I (crop I x) ∉ A} ≤ _
    rw [map_measureReal_apply ms mE]
    have hs : P.real (Cell.stored N M ⁻¹' {x | place I (crop I x) ∉ A}) =
        (P.prod P).real {w | place I (crop I (side I.1
          (Prod.map (Cell.stored N M) (Cell.stored N M) w))) ∉ A} := by
      cases hi : I.1
      · exact (measurePreserving_snd (μ := P) (ν := P)).measureReal_preimage
          (ms mE).nullMeasurableSet |>.symm
      · exact (measurePreserving_fst (μ := P) (ν := P)).measureReal_preimage
          (ms mE).nullMeasurableSet |>.symm
    rw [hs]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hp
    filter_upwards [AxisShift.quiet_pair hm (left I),AxisShift.quiet_pair hm (right I)]
      with w h₂ h₃ hw hn
    exact hw ((read_place lA h₂.1 fun z => ⟨h₂.2 z,h₃.2 z⟩).mpr hn)
  · have hc' : ∀ z, ¬ Launch X (left I) z ∧ ¬ Launch X (left I+span I) z := by
      rw [right_eq]; exact hc
    have hh := hA X hX hc' ((read_place lA hX hc).mp hx)
    intro a b ha hb h₂ h₃ h₄ x y
    have := hh a b ha hb h₂ (h₃.trans_eq (right_eq I).symm) h₄ x y
    simpa only [Interior.allowance,Variables.budget,sub_zero] using this

end TetrominoDeposition.Shells.Costs
