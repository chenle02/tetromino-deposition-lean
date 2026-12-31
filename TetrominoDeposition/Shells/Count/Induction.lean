/-
Le Chen. Iterate the uniform exterior moment bound with increasing slack. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Count.Intersect
public import TetrominoDeposition.Shells.Count.Move
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ]
  {S : Scales} {v : ℝ → ℝ} {r W C K ξ : ℝ}

lemma estimate (ho : Insertion.Original P f μ) (hc : ∀ X, RegularAxis X → Cutting X)
    (hs : S.Physical v) (hshare : Common.Shared P f μ S (v 0)) :
    Estimate P f μ S (v 0) := by
  classical
  intro C hC p hp
  clear hp
  induction p generalizing C with
  | zero =>
    intro ξ hξ
    refine ⟨fun _ _ => univ,fun D => ⟨1,ENNReal.one_lt_top,Eventually.of_forall fun r =>
      ⟨fun _ => ⟨MeasurableSet.univ,fun _ _ _ _ _ => rfl,?_⟩,
        uniform_zero P f μ hc _ _ _ _ _ D⟩⟩⟩
    rw [probReal_univ]
    exact sub_le_self _ hξ.le
  | succ p ih =>
    intro ξ hξ
    have hhalf := half_pos hξ
    obtain ⟨K,hK,hdraw⟩ := source_draw ho hc hs hshare hC hhalf
    obtain ⟨G,hG⟩ := ih (K+6*C) (by linarith only [hK,hC]) (ξ/2) hhalf
    let T (r : ℝ) := ∀ z, Draw P f μ (v 0) r (S.B r) (S.W r) C (ξ/2) K z
    let F (r : ℝ) (z : Centre) : Set AxisZ :=
      if h : Nonempty (T r) then (Classical.choice h z).G ∩ G r z else univ
    refine ⟨F,fun D => ?_⟩
    obtain ⟨A,hA,hprev⟩ := hG D
    refine ⟨sumBound p A (2*ENNReal.ofReal K) (packCount C D),
      sumBound_lt_top p hA (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) _,?_⟩
    filter_upwards [hdraw,hprev] with r hd hp
    obtain ⟨hr,hw,hd⟩ := hd
    have ht : Nonempty (T r) := ⟨fun z => Classical.choice (hd z)⟩
    let d := Classical.choice ht
    have he : F r = fun z => (d z).G ∩ G r z :=
      funext fun z => dite_eq_left ht
    rw [he]
    exact ⟨intersect_tests (fun z => ⟨(d z).meas,(d z).inside,(d z).prob⟩) hp.1,
      scale_step ho hc hC hK hr hw d hp.1 hp.2 (fun g => move_evidence hK g)⟩

end TetrominoDeposition.Shells.Count
