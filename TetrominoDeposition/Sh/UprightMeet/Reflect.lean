/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.PanelAxis
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Cell.FilmTransfer

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

universe u

/-- The right channel of the second half is a full clock at edge-first marks. -/
def rightHalf (X : Cell.AxisZ) : Counts := fun i t => (X.2 (i,true) t).toNat

lemma rightHalf_meas : Measurable rightHalf :=
  Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (measurable_of_countable Int.toNat).comp
      ((measurable_pi_apply t).comp ((measurable_pi_apply (i,true)).comp measurable_snd))

lemma all_tags (n : Counts) : Cell.stream true n full = n := by
  funext i t
  change Cell.tally true (fun _ => true) (n i t) = n i t
  induction n i t with
  | zero => rfl
  | succ k ih => rw [Cell.tally_step,ih]; rfl

lemma rightHalf_eq (n : Counts) (X : Cell.RecordZ) :
    rightHalf (X,Cell.storeField (Cell.fieldOf n full)) = n := by
  funext i t
  simp only [rightHalf,Cell.storeField,Cell.fieldOf,Int.toNat_natCast,all_tags]

lemma rightHalf_reg {X : Cell.AxisZ} (hx : RegularAxis X) : regular (rightHalf X) := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hx
  have he : rightHalf (Cell.storeField (Cell.fieldOf n b),Cell.storeField (Cell.fieldOf m c)) =
      Cell.stream true m c := by
    funext i t
    simp only [rightHalf,Cell.storeField,Cell.fieldOf,Int.toNat_natCast]
  rw [he]
  exact ((Cell.decomposition m hm c).2 true).1

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

abbrev sample (N : Ω → Counts) :=
  Prod.map (Cell.stored N (fun _ => full)) (Cell.stored N (fun _ => full))

lemma reflect_clocks (h : Clocks P N) (C : Cell.AxisZ → Cell.AxisZ)
    (hr : ∀ X, RegularAxis X → RegularAxis (C X))
    (hc : let Q := P.map (Cell.stored N (fun _ => full))
          MeasurePreserving C (Q.prod Q) (Q.prod Q)) :
    Clocks (P.prod P) (rightHalf ∘ C ∘ sample N) := by
  have mf : Measurable (sample N) := (axis_meas h).prodMap (axis_meas h)
  have m := rightHalf_meas.comp (hc.measurable.comp mf)
  have law : IdentDistrib N (rightHalf ∘ C ∘ sample N) P (P.prod P) := by
    refine ⟨h.1.aemeasurable,m.aemeasurable,?_⟩
    have e : rightHalf ∘ sample N = N ∘ Prod.snd := funext fun _ => rightHalf_eq _ _
    have eq : (P.prod P).map (sample N) = _ := (axis_law h).symm
    rw [← Measure.map_map rightHalf_meas (hc.measurable.comp mf),
      ← Measure.map_map hc.measurable mf,eq,hc.map_eq,← eq,Measure.map_map rightHalf_meas mf,
      e,← Measure.map_map h.1 measurable_snd,(measurePreserving_snd (μ := P) (ν := P)).map_eq]
  refine ⟨m, ?_, Cell.Chord.carry_independence h.1 m law (fun i f => f i)
    (fun _ => measurable_pi_apply _) h.2.2.1, ?_, ?_⟩
  · filter_upwards [axis_support h] with w hw
    intro i
    obtain ⟨e,g₁,g₂,_⟩ := rightHalf_reg (hr _ hw.1) i
    exact ⟨e,g₁,g₂⟩
  · intro i n t ht
    exact Cell.Chord.carry_independence h.1 m law
      (fun j : Fin n => fun f => f i (t j.succ) - f i (t j.castSucc))
      (fun _ => by fun_prop) (h.2.2.2.1 i n t ht)
  · intro i s t hst
    have hm : Measurable (fun f : Counts => f i t - f i s) := by fun_prop
    exact (law.comp hm).hasLaw (h.2.2.2.2 i s t hst)

end TetrominoDeposition.Sh.Upright.Trace.Meet
