/- Le Chen. B2–B4. Encounter bins and dyadic double counting, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.PartsTarget
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

variable {d : Data} {S : Scales} {C₀ c₀ D ε C₅ : ℝ} {m : Counts}

lemma faces (d : Data) (t : ℝ) (e : Bool) :
    Span (pre d.T) (atLayer d t e) ∧ Span (atLayer d t e) (post 0) := by
  have h := span_pre (tsub_le_self : d.T - t.toNNReal ≤ d.T)
  have k := span_instant (d.T - t.toNNReal)
  have a : Span (pre d.T) (atLayer d t e) := by
    cases e
    · exact h
    · exact ⟨h.1, k.2.1, h.2.2.1.trans k.2.2.1, k.2.2.2⟩
  exact ⟨a, a.2.1, (span_instant 0).2.1, a.2.2.2, le_rfl⟩

lemma earlyExclusion (hd : d.Allowed S C₀ c₀) {b : ℝ}
    (hb : 2*b + slack d D < c₀ * d.n ^ (-d.a) * S.W d.n)
    (hm : ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ p,
      d.nearWinner m A (slack d D) p →
      ∀ t ∈ Ioo 0 (d.T : ℝ), t ≤ d.n ^ (1-ε) + 1 → ∀ e : Bool,
        |((p.site (atLayer d t e) : ℝ) - p.start)| ≤ b)
    (ix : Index) (hi : ix ∈ d.pairs D m) (he : (ix.1 : ℝ) ≤ d.n ^ (1-ε)) : False := by
  obtain ⟨t,ht,ht',e,p,q,hp,hq,hx,hy,_⟩ := hi
  have hc := ht.2.le.trans (add_le_add_left he 1)
  have hl := (abs_le.mp (hm _ (by simp : d.A ∈ ({d.A,d.right} : Set Sources)) p hp t ht' hc e)).2
  have hr := (abs_le.mp (hm d.right (by simp) q hq t ht' hc e)).1
  obtain ⟨_,⟨i,hi,_⟩,_⟩ := hp.2
  obtain ⟨_,⟨j,hj,_⟩,_⟩ := hq.2
  change p.site (atLayer d t e) = ix.2 at hx
  change |(q.site (atLayer d t e) : ℝ) - ix.2| ≤ slack d D at hy
  change q.start = d.j at hj
  rw [hi,hx] at hl
  rw [hj] at hr
  linarith only [hl, hr, (abs_le.mp hy).2, hb, (hd.2.2.2.2.2 i).2.1]

lemma inBand (hg : good m) (hr : Reached d m C₅)
    (he : ¬∃ ix ∈ d.pairs D m, (ix.1 : ℝ) ≤ d.n ^ (1-(1/2:ℝ))) :
    d.pairs D m ⊆ ↑(band d C₅) := by
  intro ix hi
  have hlo := lt_of_not_ge (fun h => he ⟨ix,hi,h⟩)
  rw [show 1-(1/2:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at hlo
  obtain ⟨t,ht,ht',e,p,_,hp,_,hx,_⟩ := hi
  obtain ⟨ha,hb⟩ := faces d t e
  obtain ⟨hpr,_,hf,hs,_⟩ := cut_path hp.1 ha.2.1 ⟨ha.2.2.1,hb.2.2.1⟩
  obtain ⟨_,⟨i,hi,_⟩,_⟩ := hp.2
  have hx' := arrival_le (arrival_best hg d.A (pre d.T) (atLayer d t e) ix.2)
    (show d.A.offer i + pay (p.restrict (pre d.T) (atLayer d t e)) ∈ _ from
      ⟨_, hpr, ⟨i,hs.trans hi,rfl⟩,hf.trans hx⟩)
  have hr' := hr _ ha hb ix.2 (.inl (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hx'))
  simp only [band, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨Int.ceil_le.mpr (by linarith), ?_⟩, ?_, Int.le_floor.mpr (abs_le.mp hr').2⟩
  · have := Int.lt_ceil.mpr (ht.1.trans_lt ht'.2)
    omega
  · rw [neg_le, Int.le_floor, Int.cast_neg, neg_le]
    exact (abs_le.mp hr').1

private lemma half {I : Finset ℕ} {f g : ℕ → Prop}
    (hf : Frequent I f) (hg : Frequent I g) :
    I.card ≤ 2 * (I.filter fun j => f j ∧ g j).card := by
  have hs : (I.filter fun j => ¬(f j ∧ g j)) ⊆
      (I.filter fun j => ¬f j) ∪ (I.filter fun j => ¬g j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union] at *
    tauto
  have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hc := Finset.card_filter_add_card_filter_not (s := I) (fun j => f j ∧ g j)
  unfold Frequent at hf hg
  omega

lemma gridBound {I : Finset ℕ} (hI : I.Nonempty) (F G : ℕ → Index → Prop)
    (hf : (d.pairs D m).Finite) (hs : d.pairs D m ⊆ ↑(band d C₅))
    (hF : ∀ ix ∈ band d C₅, ix ∈ d.pairs D m → Frequent I (fun j => F j ix))
    (hG : ∀ ix ∈ band d C₅, Frequent I (fun j => G j ix)) :
    d.count D m ≤ (2 / I.card : ℝ) *
      ∑ j ∈ I, (((band d C₅).filter fun ix => F j ix ∧ G j ix).card : ℝ) := by
  let L := hf.toFinset
  have hL : L ⊆ band d C₅ := fun _ h => hs (hf.mem_toFinset.mp h)
  have h : L.card * I.card ≤ 2 * ∑ j ∈ I, ((band d C₅).filter fun ix => F j ix ∧ G j ix).card := by
    calc L.card * I.card = ∑ _ ∈ L, I.card := by simp
         _ ≤ ∑ ix ∈ L, 2 * (I.filter fun j => F j ix ∧ G j ix).card :=
           Finset.sum_le_sum fun ix hx =>
             half (hF ix (hL hx) (hf.mem_toFinset.mp hx)) (hG ix (hL hx))
         _ = 2 * ∑ j ∈ I, (L.filter fun ix => F j ix ∧ G j ix).card := by
           simp only [← Finset.mul_sum, Finset.card_filter]
           rw [Finset.sum_comm]
         _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun _ _ =>
           Finset.card_le_card (Finset.filter_subset_filter _ hL))
  rw [Data.count, ← hf.coe_toFinset, Measure.count_apply_finset, ENNReal.toReal_natCast,
    div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr hI : 0 < (I.card : ℝ))).2
  exact_mod_cast h

end TetrominoDeposition.Sh.Cuts.Parts
