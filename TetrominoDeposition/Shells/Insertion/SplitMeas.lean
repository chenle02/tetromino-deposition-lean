/-
Le Chen. S6 insertion. Subtract the counts in the chosen boxes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Support
public import TetrominoDeposition.Shells.Common.PointMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

variable {I : Type} {read : Reader}

/-- Both stored halves with the selected marked launches deleted. -/
def residual (read : Reader) (r : I → Request) (o : I → Origin)
    (J : Finset I) (X : AxisZ) : AxisZ :=
  X - Insertion.update o J 0 (fun i => read (r i).band (o i) X)

namespace Split

lemma read_meas (he : Extraction read) {b : Band} (hb : 0 < b.span) (o : Origin) :
    Measurable (read b o) :=
  (he b hb).1.comp ((measurable_const (a := o)).prodMk measurable_id)

private lemma move_count (o : Origin) (d : Code) (e : Bool) (z : Tag) (s : Time) :
    increment o d e z s = increment (o.1,0) d e (z.1-o.2,z.2) s := by
  obtain ⟨x,c⟩ := z
  unfold increment
  apply congrArg (fun S : Finset ℕ => (S.card : ℤ))
  apply Finset.filter_congr
  intro i _
  simp only [Prod.mk.injEq,zero_add]
  have hh : o.2 + (d.2 i).2.1 = x ↔ (d.2 i).2.1 = x - o.2 := by omega
  rw [hh]

lemma inc_meas (o : Origin) (e : Bool) (z : Tag) (s : Time) :
    Measurable (fun d : Code => increment o d e z s) := by
  have hp : Measurable (fun d : Code => Common.plant o.1 d Common.blank) :=
    (Common.plant_meas o.1).comp (measurable_id.prodMk measurable_const)
  simp only [Common.plant_count,Common.blank,zero_add] at hp
  simp_rw [move_count o]
  cases e
  · exact hp.snd.eval.eval
  · exact hp.fst.eval.eval

end Split

lemma residual_meas (he : Extraction read) (r : I → Request) (o : I → Origin)
    (J : Finset I) (hb : ∀ i, 0 < (r i).band.span) :
    Measurable (residual read r o J) := by
  have hm (e : Bool) (z : Tag) (s : Time) : Measurable (fun X =>
      (0:ℤ) + ∑ i ∈ J, increment (o i) (read (r i).band (o i) X) e z s) := by
    refine measurable_const.add (Finset.measurable_fun_sum _ fun i _ => ?_)
    exact (Split.inc_meas (o i) e z s).comp (Split.read_meas he (hb i) (o i))
  refine Measurable.prodMk (Measurable.of_eval fun z => Measurable.of_eval fun s => ?_)
    (Measurable.of_eval fun z => Measurable.of_eval fun s => ?_)
  · have h : Measurable (fun X : AxisZ => X.1 z s) := measurable_fst.eval.eval
    exact h.sub (hm true z s)
  · have h : Measurable (fun X : AxisZ => X.2 z s) := measurable_snd.eval.eval
    exact h.sub (hm false z s)

end TetrominoDeposition.Shells.Insertion
