/-
Le Chen. Measurable representatives with auxiliary parameters. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Joint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

/-- Agreement with a measurable set on the regular inputs.
This permits real-valued parameters alongside the stored clocks. -/
def Visible {Ω : Type} [MeasurableSpace Ω] (Y : Ω → AxisZ) (E : Ω → Prop) : Prop :=
  ∃ A : Set Ω, MeasurableSet A ∧ ∀ w, RegularAxis (Y w) → (w ∈ A ↔ E w)

namespace Visible

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {E F : Ω → Prop}
  {ι : Type} [Countable ι] {P : ι → Ω → Prop}

lemma of_meas (h : MeasurableSet {w | E w}) : Visible Y E :=
  ⟨_,h,fun _ _ => Iff.rfl⟩

lemma const (p : Prop) : Visible Y (fun _ => p) :=
  of_meas (MeasurableSet.const p)

lemma congr (h : Visible Y E) (he : ∀ w, RegularAxis (Y w) → (E w ↔ F w)) :
    Visible Y F := by
  obtain ⟨A,hm,ha⟩ := h
  exact ⟨A,hm,fun w hw => (ha w hw).trans (he w hw)⟩

lemma and (h : Visible Y E) (k : Visible Y F) : Visible Y (fun w => E w ∧ F w) := by
  obtain ⟨A,hm,ha⟩ := h
  obtain ⟨B,hn,hb⟩ := k
  exact ⟨A ∩ B,hm.inter hn,fun w hw => and_congr (ha w hw) (hb w hw)⟩

lemma neg (h : Visible Y E) : Visible Y (fun w => ¬ E w) := by
  obtain ⟨A,hm,ha⟩ := h
  exact ⟨Aᶜ,hm.compl,fun w hw => not_congr (ha w hw)⟩

lemma imp (h : Visible Y E) (k : Visible Y F) : Visible Y (fun w => E w → F w) :=
  (h.and k.neg).neg.congr fun _ _ => by simp

lemma ex (h : ∀ i, Visible Y (P i)) : Visible Y (fun w => ∃ i, P i w) := by
  choose A hm ha using h
  refine ⟨⋃ i, A i,MeasurableSet.iUnion hm,fun w hw => ?_⟩
  exact mem_iUnion.trans (exists_congr (fun i => ha i w hw))

lemma all (h : ∀ i, Visible Y (P i)) : Visible Y (fun w => ∀ i, P i w) := by
  choose A hm ha using h
  refine ⟨⋂ i, A i,MeasurableSet.iInter hm,fun w hw => ?_⟩
  exact mem_iInter.trans (forall_congr' (fun i => ha i w hw))

lemma joint {R : Type} [MeasurableSpace R] {A : R → AxisZ → Prop}
    (h : Visible Prod.snd (fun w : R × AxisZ => A w.1 w.2)) : Joint A := by
  obtain ⟨B,hm,hb⟩ := h
  exact ⟨B,hm,fun X hX _ r => hb (r,X) hX⟩

end Visible

end TetrominoDeposition.Shells.Diameter
