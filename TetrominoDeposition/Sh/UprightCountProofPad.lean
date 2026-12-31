/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Apply the integer gap lemma to four times
the threshold. Padding to either face adds nonnegative upright payment. Adapted from
Shells.Count.{ReadStay,ReadLinkPad}. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofBase
public import TetrominoDeposition.Shells.Count.ReadLinkPad

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Diameter (splice_start)
open Free (cuts)
open Shells.Count (dense_before dense_after)

variable {a b c : Layer} {X : AxisZ} {s r v B W C y : ℝ} {i j : ℤ} {p : History}

lemma pay_nonneg (hp : p.Valid X none) : 0 ≤ pay p := by
  unfold pay
  refine div_nonneg ?_ (by norm_num)
  norm_cast
  apply List.sum_nonneg
  intro n hn
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hn
  have ha := (hp.2.2.2.2.1 d hd).1
  obtain ⟨u,z,m⟩ := d
  cases z with
  | none => exact le_rfl
  | some z =>
    have hw (e : Bool) : ∀ j ∈ Graphical.readers (Cell.cell e),
        0 ≤ Graphical.weight (1,e) 0 j := by
      cases e <;> decide
    exact hw z.2 m ha

lemma read_cost_iff (hp : p.Across X none a b) :
    cost v p ≤ C*B ↔ v*(time b-time a) - C*B ≤ pay p := by
  rw [cost,History.duration,hp.2.1,hp.2.2]
  constructor <;> intro h <;> linarith only [h]

lemma link_to (hx : RegularAxis X) (hc : Cutting X) (hl : IsLayer none c)
    (ht : time c ∈ Icc s (s+r))
    (h : ∀ t ∈ cuts s r, Link v B W C y X a (before t) i j) :
    Link v B W C y X a c i j := by
  have hf : Continuous (fun t => v*(t-time a) - C*B) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const
  obtain ⟨t,hq,htc,hk⟩ := dense_before ht ((continuous_const (y := (4:ℝ))).mul hf)
  obtain ⟨p,hp,hs,hv⟩ := h t hq
  have hj : j ∈ siteWindow y (C*W) := by
    rw [← hp.2.2]
    exact hs _ ⟨hp.1.1.2.1,hp.1.1.2.2.1,le_rfl⟩
  obtain ⟨q,hq,hd,hr⟩ := Count.read_stay hx hc (.inl rfl) hl htc hj
  obtain ⟨hw,hw'⟩ := Count.read_join hc hp hq hs hd
  refine ⟨_,hw,hw',(read_cost_iff hw.1).mpr ?_⟩
  have h0 := (read_cost_iff hp.1).mp hv
  unfold pay at h0
  simp only [show time (before t) = t from rfl] at h0
  simp only [Pi.mul_apply] at hk
  have hu := hk (Bar.historyReward p) (by linarith)
  have hn := pay_nonneg hq.1.1
  rw [pay_join]
  unfold pay at hn ⊢
  linarith

lemma link_from (hx : RegularAxis X) (hc : Cutting X) (hl : IsLayer none c)
    (ht : time c ∈ Icc s (s+r))
    (h : ∀ t ∈ cuts s r, Link v B W C y X (after t) b i j) :
    Link v B W C y X c b i j := by
  have hf : Continuous (fun t => v*(time b-t) - C*B) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).sub continuous_const
  obtain ⟨t,hq,hct,hk⟩ := dense_after ht ((continuous_const (y := (4:ℝ))).mul hf)
  obtain ⟨p,hp,hs,hv⟩ := h t hq
  have hi : i ∈ siteWindow y (C*W) := by
    rw [← hp.2.1,splice_start hc hp.1.1]
    exact hs _ ⟨hp.1.1.1,le_rfl,hp.1.1.2.2.1⟩
  obtain ⟨q,hq,hd,hr⟩ := Count.read_stay hx hc hl (.inr (.inl rfl)) hct hi
  obtain ⟨hw,hw'⟩ := Count.read_join hc hq hp hd hs
  refine ⟨_,hw,hw',(read_cost_iff hw.1).mpr ?_⟩
  have h0 := (read_cost_iff hp.1).mp hv
  unfold pay at h0
  simp only [show time (after t) = t from rfl] at h0
  simp only [Pi.mul_apply] at hk
  have hu := hk (Bar.historyReward p) (by linarith)
  have hn := pay_nonneg hq.1.1
  rw [pay_join]
  unfold pay at hn ⊢
  linarith

end TetrominoDeposition.Sh.Upright.Counting
