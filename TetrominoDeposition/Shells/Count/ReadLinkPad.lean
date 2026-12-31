/-
Le Chen. Extend the incoming and outgoing links while keeping the exact cost bound. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadStay
public import TetrominoDeposition.Shells.Count.ReadDense
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (splice_join_reward splice_start)
open Free (cuts)

variable {a b c : Layer} {X : AxisZ} {s r v B W C y : ℝ} {i j : ℤ} {p : History}

lemma read_cost_iff (hp : p.Across X none a b) :
    p.cost v ≤ C*B ↔ v*(time b-time a) - C*B ≤ p.reward := by
  rw [History.cost,History.duration,hp.2.1,hp.2.2]
  constructor <;> intro h <;> linarith only [h]

lemma link_to (hx : RegularAxis X) (hc : Cutting X) (hl : IsLayer none c)
    (ht : time c ∈ Icc s (s+r))
    (h : ∀ t ∈ cuts s r, Link v B W C y X a (before t) i j) :
    Link v B W C y X a c i j := by
  have hf : Continuous (fun t => v*(t-time a) - C*B) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const
  obtain ⟨t,hq,htc,hk⟩ := dense_before ht hf
  obtain ⟨p,hp,hs,hv⟩ := h t hq
  have hj : j ∈ siteWindow y (C*W) := by
    rw [← hp.2.2]
    exact hs _ ⟨hp.1.1.2.1,hp.1.1.2.2.1,le_rfl⟩
  obtain ⟨q,hq,hd,hr⟩ := read_stay hx hc (.inl rfl) hl htc hj
  obtain ⟨hw,hw'⟩ := read_join hc hp hq hs hd
  refine ⟨_,hw,hw',(read_cost_iff hw.1).mpr ?_⟩
  have hu := hk p.reward ((read_cost_iff hp.1).mp hv)
  exact hu.trans (Int.cast_le.mpr (by rw [splice_join_reward]; exact le_add_of_nonneg_right hr))

lemma link_from (hx : RegularAxis X) (hc : Cutting X) (hl : IsLayer none c)
    (ht : time c ∈ Icc s (s+r))
    (h : ∀ t ∈ cuts s r, Link v B W C y X (after t) b i j) :
    Link v B W C y X c b i j := by
  have hf : Continuous (fun t => v*(time b-t) - C*B) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).sub continuous_const
  obtain ⟨t,hq,hct,hk⟩ := dense_after ht hf
  obtain ⟨p,hp,hs,hv⟩ := h t hq
  have hi : i ∈ siteWindow y (C*W) := by
    rw [← hp.2.1,splice_start hc hp.1.1]
    exact hs _ ⟨hp.1.1.1,le_rfl,hp.1.1.2.2.1⟩
  obtain ⟨q,hq,hd,hr⟩ := read_stay hx hc hl (.inr (.inl rfl)) hct hi
  obtain ⟨hw,hw'⟩ := read_join hc hq hp hd hs
  refine ⟨_,hw,hw',(read_cost_iff hw.1).mpr ?_⟩
  have hu := hk p.reward ((read_cost_iff hp.1).mp hv)
  exact hu.trans (Int.cast_le.mpr (by rw [splice_join_reward]; exact le_add_of_nonneg_left hr))

end TetrominoDeposition.Shells.Count
