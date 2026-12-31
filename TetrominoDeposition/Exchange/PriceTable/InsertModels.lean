/-
Le Chen. Measurable inserted counts and bits (with a jointly measurable index
surrogate that equals the true insertion index on good clock paths).
-/
module

public import TetrominoDeposition.Exchange.PriceTable.PosJoint
public import TetrominoDeposition.Exchange.PriceTable.InsertGood
public import TetrominoDeposition.Cell.LeftReading

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

namespace InsertSys

variable {X : Type*} [MeasurableSpace X] {Ncl : X → Counts} {Bcl : X → Bits}
    {rfun : X → ℝ} {zf : X → ℤ}

def insCounts (Ncl : X → Counts) (rfun : X → ℝ) (zf : X → ℤ) (x : X) : Counts :=
  Ages.Insert.addRing (zf x) (Real.toNNReal (rfun x)) (Ncl x)

def insIdxSur (Ncl : X → Counts) (rfun : X → ℝ) (zf : X → ℤ) (x : X) : ℕ :=
  CountingPath.path (fun u : Time => Ncl x (zf x) u) (Real.toNNReal (rfun x))

def insBitsSur (Ncl : X → Counts) (Bcl : X → Bits) (rfun : X → ℝ) (zf : X → ℤ)
    (x : X) : Bits :=
  Ages.Insert.addBit (zf x) (insIdxSur Ncl rfun zf x) true (Bcl x)

lemma insCounts_meas (hN : Measurable Ncl) (hrfun : Measurable rfun) (hzf : Measurable zf) :
    Measurable (insCounts Ncl rfun zf) := by
  have hrIns : Measurable (fun x : X => Real.toNNReal (rfun x)) :=
    continuous_real_toNNReal.measurable.comp hrfun
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro t
  change Measurable (fun x : X => Ncl x i t +
    (if i = zf x ∧ Real.toNNReal (rfun x) ≤ t then 1 else 0))
  have h1 : Measurable (fun x : X => Ncl x i t) := (measurable_pi_apply t).comp ((measurable_pi_apply i).comp hN)
  have hC : MeasurableSet {x : X | i = zf x ∧ Real.toNNReal (rfun x) ≤ t} :=
    (measurableSet_eq_fun measurable_const hzf).inter (measurableSet_le hrIns measurable_const)
  exact h1.add (Measurable.ite hC measurable_const measurable_const)

lemma insIdxSur_meas (hN : Measurable Ncl) (hrfun : Measurable rfun) (hzf : Measurable zf) :
    Measurable (insIdxSur Ncl rfun zf) := by
  have hrow : Measurable (fun x : X => fun u : Time => Ncl x (zf x) u) := by
    apply Measurable.of_eval
    intro u
    intro T hT
    have heq : (fun x : X => Ncl x (zf x) u) ⁻¹' T =
        ⋃ k : ℤ, (zf ⁻¹' {k}) ∩ (fun x : X => Ncl x k u) ⁻¹' T := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact ⟨zf x, rfl, hx⟩
      · rintro ⟨k, hk, hx⟩
        rwa [← hk] at hx
    rw [heq]
    apply MeasurableSet.iUnion
    intro k
    have hfk : Measurable (fun x : X => Ncl x k u) :=
      (measurable_pi_apply u).comp ((measurable_pi_apply k).comp hN)
    exact (hzf (measurableSet_singleton k)).inter (hfk hT)
  have hrIns : Measurable (fun x : X => Real.toNNReal (rfun x)) :=
    continuous_real_toNNReal.measurable.comp hrfun
  exact right_meas.comp (hrow.prodMk hrIns)

lemma insBitsSur_meas (hN : Measurable Ncl) (hB : Measurable Bcl) (hrfun : Measurable rfun)
    (hzf : Measurable zf) : Measurable (insBitsSur Ncl Bcl rfun zf) := by
  have hmSur : Measurable (insIdxSur Ncl rfun zf) := insIdxSur_meas hN hrfun hzf
  have hB' : ∀ q : ℤ × ℕ, Measurable (fun x : X => Bcl x q) :=
    fun q => (measurable_pi_apply q).comp hB
  apply Measurable.of_eval
  intro p
  change Measurable (fun x : X => if p.1 = zf x then
    (if p.2 < insIdxSur Ncl rfun zf x then Bcl x p
     else if p.2 = insIdxSur Ncl rfun zf x then true else Bcl x (p.1, p.2 - 1))
    else Bcl x p)
  have hC0 : MeasurableSet {x : X | p.1 = zf x} :=
    measurableSet_eq_fun measurable_const hzf
  have hC1 : MeasurableSet {x : X | p.2 < insIdxSur Ncl rfun zf x} :=
    measurableSet_lt measurable_const hmSur
  have hC2 : MeasurableSet {x : X | p.2 = insIdxSur Ncl rfun zf x} :=
    measurableSet_eq_fun measurable_const hmSur
  exact Measurable.ite hC0 (Measurable.ite hC1 (hB' p)
    (Measurable.ite hC2 measurable_const (hB' (p.1, p.2 - 1)))) (hB' p)

omit [MeasurableSpace X] in
lemma insIdxSur_eq_of_good {Ncl : X → Counts} {rfun : X → ℝ} {zf : X → ℤ} {x : X}
    (hg : Graphical.good (Ncl x)) :
    insIdxSur Ncl rfun zf x = Ncl x (zf x) (Real.toNNReal (rfun x)) :=
  right_read (hg.1 (zf x)).2.1 (hg.1 (zf x)).2.2.1 _

omit [MeasurableSpace X] in
lemma insBitsSur_eq_of_good {Ncl : X → Counts} {Bcl : X → Bits} {rfun : X → ℝ} {zf : X → ℤ}
    {x : X} (hg : Graphical.good (Ncl x)) :
    insBitsSur Ncl Bcl rfun zf x =
      Ages.Insert.addBit (zf x) (Ncl x (zf x) (Real.toNNReal (rfun x))) true (Bcl x) := by
  unfold insBitsSur
  rw [insIdxSur_eq_of_good hg]

end InsertSys

end TetrominoDeposition.Exchange.PriceTable
