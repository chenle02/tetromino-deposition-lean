/-
Le Chen. Confined links with variable spatial endpoints at fixed layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (read_start read_finish read_reward read_site Probe probe probe_read probe_pair
  probe_isLayer)

variable {v B W C y : ℝ} {X : AxisZ} {a b : Layer} {i j : AxisZ → ℤ}

def linkSet (v B W C y : ℝ) (a b : Layer) (i j : AxisZ → ℤ) : Set AxisZ :=
  {X | ∃ k : Script, X ∈ readSet a b k ∧ (readHistory a b k X).start = i X ∧
    (readHistory a b k X).finish = j X ∧ (readHistory a b k X).cost v ≤ C*B ∧
    ∀ n : Probe, probe a b n X ∈ Icc a b →
      (readHistory a b k X).site (probe a b n X) ∈ siteWindow y (C*W)}

lemma linkSet_meas (v B W C y : ℝ) (a b : Layer) (hi : Measurable i) (hj : Measurable j) :
    MeasurableSet (linkSet v B W C y a b i j) := by
  refine test_exists fun k => ?_
  have hc : Measurable (fun X => (readHistory a b k X).cost v) :=
    (measurable_const (a := v*(time b-time a))).sub
      ((measurable_of_countable fun n : ℤ => (n:ℝ)).comp (read_reward a b k))
  refine (readSet_meas a b k).inter ((measurableSet_eq_fun (read_start a b k) hi).inter
    ((measurableSet_eq_fun (read_finish a b k) hj).inter
      ((measurableSet_le hc measurable_const).inter (test_forall fun n => ?_))))
  have hm := probe_read a b n
  exact test_imp (hm.inside a b) ((Set.to_countable _).measurableSet.preimage (read_site a b k hm))

lemma linkSet_iff (hx : RegularAxis X) :
    X ∈ linkSet v B W C y a b i j ↔ Link v B W C y X a b (i X) (j X) := by
  constructor
  · rintro ⟨k,hk,hi,hj,hv,h⟩
    have hp := (readHistory_valid hx hk).1
    refine ⟨_,⟨readHistory_valid hx hk,hi,hj⟩,?_,hv⟩
    intro c hc
    obtain ⟨n,_,hl,hr,he,_⟩ := probe_pair hx hp hp hp.1 hc.2.1 b
    rw [← he]
    exact h n ⟨hl,hr.trans hc.2.2⟩
  · rintro ⟨p,⟨hp,hi,hj⟩,h,hv⟩
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hx).mp hp
    exact ⟨k,hk,hi,hj,hv,fun n hn => h _ ⟨probe_isLayer hp.1.1 hp.1.2.1 n X,hn⟩⟩

end TetrominoDeposition.Shells.Count
