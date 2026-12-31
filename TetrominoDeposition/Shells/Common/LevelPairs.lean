/-
Le Chen. A finite union bound for separate uses on the good displacement event. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelProof
public import TetrominoDeposition.Shells.Common.GainMass
public import TetrominoDeposition.Shells.Common.PathProof
public import TetrominoDeposition.Shells.Transfers.Proof
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)
  {u b W y x L : ℝ} {E F : Set AxisZ}

lemma Supply.transport (h : MeasurableSet E) :
    D.P.real (D.f ⁻¹' E) = D.μ.real E :=
  congrArg ENNReal.toReal (D.pres.measure_preimage h.nullMeasurableSet)

lemma Supply.measures {Q : AxisZ → Prop} (he : Reads Q E) (hf : Reads Q F) :
    D.μ.real E = D.μ.real F := le_antisymm
  (D.compare he.1 hf.1 fun _ h => fun ht => (hf.2 _ h).mpr ((he.2 _ h).mp ht))
  (D.compare hf.1 he.1 fun _ h => fun ht => (he.2 _ h).mpr ((hf.2 _ h).mp ht))

lemma translated_pairs (hb : 0 < b) (hw : 4 ≤ W) (hx : 0 < x) (hl : 0 < L)
    (he : Reads (Reaches (D.v 0) u b W x y) E) :
    D.P.real {ω | Limits (D.v 0) u b y W L (D.f ω) ∧
      TwoUses (D.v 0) u (u+b) (3*W) x y y (D.f ω)} ≤ 10000*(D.μ.real E)^2 := by
  obtain ⟨B,hB,h⟩ := D.uses u (u+b) (lt_add_of_pos_right _ hb) W x y (by linarith) hx
  choose A hA using h
  let T (i j : ℤ) := D.f ⁻¹' (A i j)
  let U (i : ℤ) := ⋃ j ∈ shifts W, T i j
  have ht (i j : ℤ) : D.P.real (T i j) ≤ (D.μ.real E)^2 := by
    unfold T
    rw [D.transport (hA i j).1.1,D.measures he hB]
    unfold Measure.real
    rw [← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) (hA i j).2
  have hs : ((shifts W).card:ℝ) ≤ 100 := by exact_mod_cast shifts_card W
  have hu (i : ℤ) : D.P.real (U i) ≤ 100*(D.μ.real E)^2 := by
    refine (measureReal_biUnion_finset_le _ (T i)).trans
      ((Finset.sum_le_sum fun j _ => ht i j).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  refine le_trans ?_ ((measureReal_biUnion_finset_le (shifts W) U).trans
    ((Finset.sum_le_sum fun i _ => hu i).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.reg] with ω hω hbad
    obtain ⟨hd,p,q,hp,hq,ha⟩ := hbad
    have hc := cover_success (D.cut _ hω.1) hw hl hx hd.1 hd.2
    obtain ⟨i,hi,hp'⟩ := hc p hp
    obtain ⟨j,hj,hq'⟩ := hc q hq
    exact mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,hj,
      ((hA i j).1.2 _ hω.1).mpr ⟨p,q,hp',hq',ha⟩⟩⟩
  · rw [Finset.sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (D.μ.real E))]

end TetrominoDeposition.Shells.Common
