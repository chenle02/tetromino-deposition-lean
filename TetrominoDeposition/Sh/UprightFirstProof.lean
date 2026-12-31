/- Le Chen. T:sh-order, I14d. J1 of L:sh-i14, the first success. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightFirstProofWeights
public import TetrominoDeposition.Sh.UprightFirstProofTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Graphical Shells
open Exchange (Pairs)
open Shells.Variables (radius side)

variable {t : Swap.Trial} {G : Set Pairs}

lemma original_copy (hM : t.M.Law) {z : Pairs → Pairs} (hz : Measurable z) (k : Bool) :
    Copy (data t k) t.M (fun x => side k (z x).2) (fun x => side k (z x).1) where
  law := hM
  clock := by cases k; exact hz.snd.snd; exact hz.snd.fst
  cut := by cases k; exact hz.fst.snd; exact hz.fst.fst

lemma aligned_meas (hM : t.M.Law) (hg : t.B.Geometry)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T)) (j : ℕ) (l : Bool) :
    MeasurableSet {x | aligned t j x l} := by
  have hz (k : Bool) : Measurable fun x : Pairs =>
      if k = l then x else t.M.swap t.T (t.B.box j) x :=
    Measurable.ite (test_const _) measurable_id (op.swap_meas _)
  have h (k : Bool) := original_copy (t := t) hM (hz k) k
  exact (test_forall fun k => (h k).works_meas t hg j).inter ((h true).arrays_meas (h false) _)

lemma permuted (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (j : ℕ) (x : Pairs) (l : Bool) :
    aligned t j ((patch t j).swap x) l ↔ aligned t j x (!l) := by
  have e (k : Bool) : assigned t j ((patch t j).swap x) k l = assigned t j x k (!l) := by
    cases k <;> cases l <;> simp [assigned,patch,Exchange.Radii.radius,op.twice _ x]
  simp only [aligned,e]

lemma fixed (hc : Windows.Comparison) (hM : t.M.Law) (hg : t.B.Geometry)
    (hU : Variables.LocalTests t.B.S.B (t.M.fresh.map Exchange.values) t.B.U)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T)) (o : Exchange.Cut × Exchange.Cut)
    (law : t.M.Preserves t.T G (t.M.fixed o)) (j : ℕ) :
    Ordered.FixedLaws (t.M.fixed o) t.M.fresh (weights t) (patch t j) := by
  have hμ := hM.1
  have hs : t.B.hole j ≤ t.B.box j :=
    Exchange.Radii.hole_small (by unfold radius; positivity) (by linarith [hg.2.2.1.2])
  exact {
    swap_law := law.swap _
    swap_twice := op.twice _
    fill_law := law.fill _
    overwrite := op.overwrite _
    flip_law := Measure.measurePreserving_swap
    commute := op.commute _ _ hs
    shell_meas := (hU.split _ hg.1 _ _ _ j).2.1.preimage (Exchange.Ops.view_meas hM.2.2.2.1 t.T)
    shell_swap := Swap.Trial.inner_swap hg hU op le_rfl
    windows_meas := aligned_meas hM hg op j
    permute := permuted op j
    original := ae_of_all _ fun x k => Exchange.Radii.value_self (w := weights t) x k
    assign := ae_of_all _ fun x k i => Exchange.Radii.value_swap (w := weights t) op x k i
    agree := by
      filter_upwards [law.full, link_at hM o j] with x hx hl ha l
      exact agree hc hg op hx hl (ha l)
  }

theorem first {g : ℝ → ℝ} (hc : Windows.Comparison) (hM : t.M.Law)
    (hp : t.B.S.Physical g) (hg : t.B.Geometry)
    (hU : Variables.LocalTests t.B.S.B (t.M.fresh.map Exchange.values) t.B.U) : First t := by
  intro o _ js hs
  have hμ := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  obtain ⟨G,op,laws⟩ := hM.2.2.2.2 t.T
  have law := Swap.Space.at_pair hμ op laws o
  have hf := fixed hc hM hg hU op o law
  have hw : ∀ r ∈ js.map (patch t), Ordered.FixedLaws (t.M.fixed o) t.M.fresh (weights t) r := by
    intro r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    exact hf j
  have hn : (js.map (patch t)).Pairwise Ordered.Nested := by
    rw [List.pairwise_map]
    refine hs.2.imp ?_
    intro j k h
    have hr : radius k ≤ radius j := pow_le_pow_right₀ (by norm_num) h.1.le
    have he : t.B.box k ≤ t.B.hole j := Exchange.Radii.hole_le hp (by linarith [hg.1])
      (by unfold radius; positivity) hr h.2
    exact ⟨fun x a => op.inside _ _ he x a, Swap.Trial.inner_swap hg hU op h.1.le⟩
  exact ⟨fun j _ => ⟨(hf j).good_meas,(hf j).good_joint⟩,Ordered.stopped_meas hw,
    Ordered.first_exchange hw hn,Ordered.exchange_twice hw hn,Ordered.exchange_law hw hn,
    Ordered.exchange_weights hw⟩

theorem firstStops (hc : Windows.Comparison) : FirstStops := by
  intro M B g hM hp hg _ _ _ _ hU
  exact Eventually.of_forall fun n l _ => ⟨link hM, first hc hM hp hg hU⟩

end TetrominoDeposition.Sh.Upright.Matching

namespace TetrominoDeposition.Sh

theorem uprightFirst.{u} : UprightFirst.{u} := fun _ hc => Upright.Matching.firstStops hc

end TetrominoDeposition.Sh
