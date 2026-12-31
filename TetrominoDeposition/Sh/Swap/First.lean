/- Le Chen. J1–J3. First success at fixed cuts, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.Condition
public import TetrominoDeposition.Sh.Swap.Comparison
public import TetrominoDeposition.Sh.Swap.Windows
public import TetrominoDeposition.Exchange.Radii.Patch
public import TetrominoDeposition.Ordered.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {G : Set Pairs} {Q : Measure Pairs}

def originalRecord (hM : t.M.Law) {E : Type*} [MeasurableSpace E]
    {z : E → Pairs} (hz : Measurable z) (k : Bool) :
    Record (fun x => t.original (z x) k) where
  data := ⟨t.T.toNNReal,_,_,fun _ => ⟨rfl,rfl,rfl⟩⟩
  clock := fun x => side k (z x).2
  law := ⟨t.M,hM⟩
  meas := by cases k; exact hz.snd.snd; exact hz.snd.fst
  eq := fun _ => rfl
  cut := by cases k; exact hz.fst.snd; exact hz.fst.fst

lemma aligned_read (hM : t.M.Law) (hg : t.B.Geometry)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T)) (j : ℕ) (l : Bool) :
    MeasurableSet {x | t.aligned j x l} := by
  let recd : ∀ k, Record (fun x => t.assigned j x k l) := fun k =>
    originalRecord (t := t) hM
      (z := fun x => if k = l then x else t.M.swap t.T (t.B.box j) x)
      (Measurable.ite (test_const _) measurable_id (op.swap_meas _)) k
  exact (test_forall fun k => (recd k).works t j hg).inter
    (arrays_meas (recd true) (recd false) _)

lemma permuted (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (j : ℕ) (x : Pairs) (l : Bool) :
    t.aligned j ((t.patch j).swap x) l ↔ t.aligned j x (!l) := by
  have e (k : Bool) : t.assigned j ((t.patch j).swap x) k l = t.assigned j x k (!l) := by
    cases k <;> cases l <;> simp [assigned,patch,Radii.radius,op.twice _ x]
  simp only [aligned,e]

lemma inner_swap (hg : t.B.Geometry) (hU : Variables.LocalTests t.B.S.B
    (t.M.fresh.map values) t.B.U)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T)) {l j : ℕ} (hl : l ≤ j)
    (x : Pairs) : (t.patch l).swap x ∈ t.inner j ↔ x ∈ t.inner j := by
  change view t.M.C t.T (t.M.swap t.T (Match.hole t.B.S (radius l) t.B.D 1) x) ∈
    Variables.inside t.B.U t.B.σ t.B.Z t.B.D t.B.h j ↔ _
  rw [Radii.hole_cylinder]
  refine Radii.swap_test op (fun X => ?_) x
  simp only [Variables.inside,Variables.test,mem_ofPred_eq,hU.invariant _ hg.1 _ j l hl X]

lemma fixed (hM : t.M.Law) (hg : t.B.Geometry) (hl : 1 ≤ t.L)
    (hU : Variables.LocalTests t.B.S.B (t.M.fresh.map values) t.B.U)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (law : t.M.Preserves t.T G Q) (j : ℕ) :
    Ordered.FixedLaws Q t.M.fresh t.weights (t.patch j) := by
  have hμ := hM.1
  have hb : t.B.hole j ≤ t.B.box j :=
    Radii.hole_small (by unfold radius; positivity) (by linarith [hg.2.2.1.2])
  exact {
    swap_law := law.swap _
    swap_twice := op.twice _
    fill_law := law.fill _
    overwrite := op.overwrite _
    flip_law := Measure.measurePreserving_swap
    commute := op.commute _ _ hb
    shell_meas := (hU.split _ hg.1 _ _ _ j).2.1.preimage (Ops.view_meas hM.2.2.2.1 t.T)
    shell_swap := inner_swap hg hU op le_rfl
    windows_meas := aligned_read hM hg op j
    permute := permuted op j
    original := ae_of_all _ fun x k => Radii.value_self (w := t.weights) x k
    assign := ae_of_all _ fun x k i => Radii.value_swap (w := t.weights) op x k i
    agree := law.full.mono fun _ hx h l => agree op hx hg hl l (h l)
  }

lemma first {g : ℝ → ℝ} (hM : t.M.Law) (hp : t.B.S.Physical g)
    (hg : t.B.Geometry) (hl : 1 ≤ t.L)
    (hU : Variables.LocalTests t.B.S.B (t.M.fresh.map values) t.B.U) : t.First := by
  intro o _ js hs
  have hμ := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  obtain ⟨G,op,laws⟩ := hM.2.2.2.2 t.T
  have law := Space.at_pair hμ op laws o
  have hf := fixed hM hg hl hU op law
  have hw : ∀ r ∈ js.map t.patch, Ordered.FixedLaws (t.M.fixed o) t.M.fresh t.weights r := by
    intro r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    exact hf j
  have hn : (js.map t.patch).Pairwise Ordered.Nested := by
    rw [List.pairwise_map]
    refine hs.2.imp ?_
    intro j k h
    have hr : radius k ≤ radius j := pow_le_pow_right₀ (by norm_num) h.1.le
    have he : t.B.box k ≤ t.B.hole j := Radii.hole_le hp (by linarith [hg.1])
      (by unfold radius; positivity) hr h.2
    exact ⟨fun x a => op.inside _ _ he x a,inner_swap hg hU op h.1.le⟩
  exact ⟨fun j _ => ⟨(hf j).good_meas,(hf j).good_joint⟩,Ordered.stopped_meas hw,
    Ordered.first_exchange hw hn,Ordered.exchange_twice hw hn,Ordered.exchange_law hw hn,
    Ordered.exchange_weights hw⟩

end Trial

theorem firstStops : FirstStops := by
  intro M B g hM hp hg hb _ _ _ hU
  have ht : Tendsto (fun n : ℕ => Real.log (2+(n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop 1] with n hn
  intro l t _
  exact Trial.first (t := t) hM hp hg (Real.one_le_rpow hn hb.le) hU

end TetrominoDeposition.Sh.Swap
