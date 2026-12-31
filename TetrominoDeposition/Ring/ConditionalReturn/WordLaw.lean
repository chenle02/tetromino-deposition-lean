/-
Le Chen. The marked ring word on a translated deterministic time interval. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Target
public import TetrominoDeposition.Ring.Lift.RingLaw
public import TetrominoDeposition.Ring.Blocks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {t u : Time}

/-- Conditional on the entire count path, dropping the initial count
from the independent stream preserves its infinite product law. -/
private lemma elapsed_iid {E : Type} [MeasurableSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] {K : Ω → Time → ℕ} {Z : Ω → ℕ → E} {Q : Measure ℕ}
    (mk : Measurable K) (hz : IID P ν Z) (hi : IndepFun K Z P)
    (hx : HasLaw (fun ω => K ω u - K ω t) Q P)
    (hy : HasLaw (fun ω => K ω (u-t)) Q P) :
    IdentDistrib (fun ω => (K ω u - K ω t, fun i => Z ω (K ω t + i)))
      (fun ω => (K ω (u-t),Z ω)) P P := by
  let R := Measure.infinitePi fun _ : ℕ => ν
  have : IsProbabilityMeasure R := by unfold R; infer_instance
  have : IsProbabilityMeasure (P.map K) :=
    (Measure.isProbabilityMeasure_map_iff mk.aemeasurable).mpr inferInstance
  have lz : HasLaw Z R P := hz.2.1.hasLaw_infinitePi hz.2.2 hz.1.aemeasurable
  let f (k : Time → ℕ) := k u - k t
  let g (k : Time → ℕ) (z : ℕ → E) (i : ℕ) := z (k t + i)
  have mf : Measurable f := (measurable_pi_apply u).sub (measurable_pi_apply t)
  have pf : MeasurePreserving f (P.map K) Q := by
    refine ⟨mf,?_⟩
    rw [Measure.map_map mf mk]
    exact hx.map_eq
  have mg : Measurable (uncurry g) := by
    have shift : Measurable (fun p : ℕ × (ℕ → E) => fun i => p.2 (p.1 + i)) :=
      measurable_from_prod_countable_right fun j =>
        Measurable.of_eval fun i => measurable_pi_apply (j+i)
    have aux : Measurable (fun p : (Time → ℕ) × (ℕ → E) => (p.1 t, p.2)) :=
      ((measurable_pi_apply t).comp measurable_fst).prodMk measurable_snd
    exact shift.comp aux
  have hp : MeasurePreserving (fun p : (Time → ℕ) × (ℕ → E) => (f p.1,g p.1 p.2))
      ((P.map K).prod R) (Q.prod R) := by
    refine pf.skew_product (g := g) mg ?_
    exact Eventually.of_forall fun k =>
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν)
        (f := fun i : ℕ => k t + i) (fun _ _ e => Nat.add_left_cancel e)
  exact (hp.hasLaw.comp (hi.hasLaw_prod (hasLaw_map mk.aemeasurable) lz)).identDistrib
    ((hi.comp (measurable_pi_apply (u-t)) measurable_id).hasLaw_prod hy lz)

attribute [local instance] Lift.wordSpace Lift.wordSingleton

private def decode {L : ℕ} (p : ℕ × (ℕ → Sources L)) : List (Letter L) :=
  (List.range p.1).map fun i => ((p.2 i).1,Cell.cell (p.2 i).2)

private lemma decode_meas (L : ℕ) [NeZero L] : Measurable (decode (L := L)) := by
  refine measurable_from_prod_countable_right fun n => ?_
  have m : Measurable (fun z : ℕ → Sources L => fun i : Fin n => z i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  simp only [decode,prefix_list]
  exact (measurable_of_countable (fun y : Fin n → Sources L =>
    List.ofFn fun i => ((y i).1,Cell.cell (y i).2))).comp m

private lemma drop_prefix {E : Type} (f : ℕ → E) (n k : ℕ) :
    ((List.range n).map f).drop k = (List.range (n-k)).map (fun i => f (k+i)) := by
  apply List.ext_getElem <;> simp

/-- The entire word on (t,u] has the law of a fresh word of duration u−t,
including the case of an empty interval. -/
lemma word_law {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}
    (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M) (htu : t ≤ u) :
    IdentDistrib (fun ω => (word L (N ω) (M ω) u).drop (total (sites L (N ω)) t))
      (fun ω => word L (N ω) (M ω) (u-t)) P P := by
  obtain ⟨mk,hz,hi⟩ := colourRanks_law L hm
  have h := elapsed_iid (t := t) (u := u) mk hz hi
    (total_increment_law L hm.1 htu) (total_law L hm.1 (u-t))
  simp only [word,drop_prefix]
  exact h.comp (decode_meas L)

end TetrominoDeposition.Ring.Returns
