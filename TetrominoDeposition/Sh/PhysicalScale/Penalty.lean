/-
Le Chen. II, Chapter 20. Adapted from Cell.PhysicalModulusCellTest and Bridge for the
length reward.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Words

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell Endgame
open Cell.PhysicalModulus Cell.PhysicalScaleRatio

def sqPenWinPred (n : Counts) (b : Marks) (v0 Bs pen : ℝ) (s t' : Time) (z : ℝ) : Prop :=
  ∀ x y q : ℤ, |(y : ℝ) - z| ≤ Bs ^ 2 →
    q ∈ prices n b s t' x y →
    (q : ℝ) - ((t' : ℝ) - (s : ℝ)) * v0 + |(x : ℝ) - (y : ℝ)| / (2 * Bs) ≤ pen * Bs

def sqPenGoodRec (v0 Bs pen z : ℝ) (s t' : Time) : Set (Counts × Marks) :=
  ⋂ (y : ℤ), {r : Counts × Marks |
    |(y : ℝ) - z| ≤ Bs ^ 2 →
      run 1 r.1 Sh.full s (fun x : ℤ => |(x : ℝ) - y| / (2 * Bs)) t' y ≤
          ((t' : ℝ) - (s : ℝ)) * v0 + pen * Bs}

lemma sqMeasurableSet_penGoodRec (v0 Bs pen z : ℝ) (s t' : Time) :
    MeasurableSet (sqPenGoodRec v0 Bs pen z s t') := by
  apply MeasurableSet.iInter
  intro y
  exact measurableSet_const_imp (p := |(y : ℝ) - z| ≤ Bs ^ 2)
    (measurableSet_le (run_meas s t' (fun x : ℤ => |(x : ℝ) - y| / (2 * Bs)) y)
      measurable_const)

lemma sqPenGoodRec_mem_iff {n : Counts} {b : Marks} {v0 Bs pen : ℝ} {s t' : Time} {z : ℝ}
    (hn : good n) (_hBs : 0 < Bs) :
    ((n, b) : Counts × Marks) ∈ sqPenGoodRec v0 Bs pen z s t' ↔
      sqPenWinPred n b v0 Bs pen s t' z := by
  have hG (y : ℤ) := run_maximum (s := s) (t := t') hn b
    (fun x : ℤ => |(x : ℝ) - y| / (2 * Bs)) y
  constructor
  · intro h x y q hy hq
    have h₁ := (hG y).2 ⟨x,q,hq,rfl⟩
    have h₂ := (Set.mem_iInter.mp h y) hy
    dsimp only at h₁ h₂
    linarith only [h₁,h₂]
  · intro h
    apply Set.mem_iInter.mpr
    intro y hy
    obtain ⟨x,q,hq,he⟩ := (hG y).1
    have hp := h x y q hy hq
    dsimp only at he ⊢
    linarith only [hp,he]

lemma sqWeightsAt_modSlab_iff {n : Counts} (hn : good n) (b : Marks) (w D s t : Time)
    (htD : t ≤ D) (x y q : ℤ) :
    q ∈ prices (modSlab n b w (w + D)).1 (modSlab n b w (w + D)).2 s t x y ↔
      q ∈ prices n b (w + s) (w + t) x y := by
  unfold prices
  constructor
  · rintro ⟨cs, hcs⟩
    exact ⟨cs, (word_slab hn b w D s t htD).mp hcs⟩
  · rintro ⟨cs, hcs⟩
    exact ⟨cs, (word_slab hn b w D s t htD).mpr hcs⟩

lemma sqPenWinPred_modSlab_iff {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    (v0 Bs pen : ℝ) (s t' : Time) (ht'D : t' ≤ D) (z_c : ℝ) :
    sqPenWinPred (modSlab n b w (w + D)).1 (modSlab n b w (w + D)).2 v0 Bs pen s t' z_c ↔
      sqPenWinPred n b v0 Bs pen (w + s) (w + t') z_c := by
  have hdur : (((w + t' : Time) : ℝ) - ((w + s : Time) : ℝ)) =
      ((t' : ℝ) - (s : ℝ)) := by
    simp only [NNReal.coe_add]
    ring
  unfold sqPenWinPred
  rw [hdur]
  constructor
  · intro h x y q hy hq
    exact h x y q hy ((sqWeightsAt_modSlab_iff hn b w D s t' ht'D x y q).mpr hq)
  · intro h x y q hy hq
    exact h x y q hy ((sqWeightsAt_modSlab_iff hn b w D s t' ht'D x y q).mp hq)

lemma sqMem_penGoodRec_modSlab_iff {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    (v0 Bs pen : ℝ) (s t' : Time) (_hst : s ≤ t') (ht'D : t' ≤ D) (hBs : 0 < Bs)
    (z_c : ℝ) :
    modSlab n b w (w + D) ∈ sqPenGoodRec v0 Bs pen z_c s t' ↔
      sqPenWinPred n b v0 Bs pen (w + s) (w + t') z_c := by
  have hgood : good (modSlab n b w (w + D)).1 := good_modSlab hn b w (w + D)
  have h1 := sqPenGoodRec_mem_iff (n := (modSlab n b w (w + D)).1)
    (b := (modSlab n b w (w + D)).2) (v0 := v0) (Bs := Bs) (pen := pen)
    (s := s) (t' := t') (z := z_c) hgood hBs
  exact h1.trans (sqPenWinPred_modSlab_iff hn b w D v0 Bs pen s t' ht'D z_c)

end TetrominoDeposition.Sh.PhysicalScale
