/-
T:sh-order, unit 7. Dyadic cut times for arbitrary marks, measurable rewards on the two
windows and the unlaunched base total. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Bar.PriceIntTarget
public import TetrominoDeposition.Bar.SampleMeasTarget
public import TetrominoDeposition.Bar.PriceBound
public import TetrominoDeposition.Exchange.PriceTable.JointPval

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Bar

open Graphical Cell Exchange.PriceTable Speed.AffineTails

universe u

/-- The next grid point is eventually before the end and before every
strictly later ring that can enter the backward search. -/
private lemma grid_gap {n : Counts} (hn : good n) {r : ℝ} (hr : 0 ≤ r)
    {t : Time} (ht : r < (t : ℝ)) (y : ℤ) :
    ∀ᶠ k : ℕ in atTop, gridRaw k r ≤ (t : ℝ) ∧
      ∀ v ∈ ringTimesSet n t {y}, ¬ (r < v ∧ v ≤ gridRaw k r) := by
  have hf := ringTimesSet_finite (n := n) (t := t) (J := {y}) hn.1
  obtain ⟨δ, hδ, gap⟩ := finset_gap hf.toFinset r
  have h := gridRaw_tendsto hr
  filter_upwards [h.eventually (Iio_mem_nhds ht),
    h.eventually (Iio_mem_nhds (lt_add_of_pos_right r hδ))] with k hk hk'
  refine ⟨le_of_lt hk, fun v hv hbad => ?_⟩
  exact (not_le_of_gt hk') ((gap v (hf.mem_toFinset.mpr hv) hbad.1).trans hbad.2)

theorem gridPassage : GridPassage := by
  intro n m hn r hr x y
  constructor
  · intro t ht
    filter_upwards [grid_gap hn hr ht y] with k hk
    exact passage_eq_all_of_no_ring_good hn hr (gridRaw_bounds hr).1 hk.1 hk.2
      x y (Finset.mem_singleton_self y)
  · intro a ha
    let t := (r + 1).toNNReal
    have ht : r < (t : ℝ) := by
      rw [show (t : ℝ) = r + 1 from Real.coe_toNNReal _ (by positivity)]
      exact lt_add_one _
    filter_upwards [grid_gap hn hr ht y] with k hk
    have hcoe : (gridTime k r : ℝ) = gridRaw k r :=
      Real.coe_toNNReal _ (gridRaw_nonneg hr)
    have hle : gridTime k r ≤ t := NNReal.coe_le_coe.mp (hcoe.trans_le hk.1)
    refine (passage_eq_right_end_good (J := {y}) (t2 := gridTime k r) hn ha
      (Real.toNNReal_le_toNNReal (gridRaw_bounds hr).1) hle ?_
      x y (Finset.mem_singleton_self y)).symm
    simpa only [Real.coe_toNNReal r hr, hcoe] using hk.2

/-- For cuts at or beyond the horizon both windows in this comparison
are empty. Truncate the real time before rounding it. -/
private lemma grid_after {n : Counts} (hn : good n) (m : Marks) (r t : Time) (y z : ℤ) :
    ∀ᶠ k : ℕ in atTop, passage n m (gridTime k r) t y z = passage n m r t y z := by
  rcases lt_or_ge r t with h | h
  · filter_upwards [(gridPassage n m hn r r.2 y z).1 t h] with k hk
    simpa only [Real.toNNReal_coe] using hk.symm
  · exact Eventually.of_forall fun k => by
      have ht : t ≤ gridTime k r := h.trans (NNReal.coe_le_coe.mp
        ((gridRaw_bounds (m := k) r.2).1.trans_eq
          (Real.coe_toNNReal _ (gridRaw_nonneg r.2)).symm))
      rw [passage_le ht, passage_le h]

/-- Unit 6 supplies only the fixed-time models. Each grid has countable
range, and the window values agree eventually on the good set. -/
theorem cutScoresMeas (fixed : ScoresMeas.{u}) : CutScoresMeas.{u} := by
  intro X _ N M R S hN hM hR hS hg y z
  let T : X → Time := fun x => (R x).toNNReal
  have hT : Measurable (fun x => (T x : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (continuous_real_toNNReal.measurable.comp hR)
  have hfix := (fixed X N M S hN hM hS hg).1
  have coord (k : ℕ) : Measurable (fun x => ⌈(T x : ℝ) * (2 : ℝ) ^ k⌉) :=
    (ceil_mul_meas k).comp hT
  constructor
  · intro hor
    refine ⟨WbMeas.limW (Fm := fun k x => pval (N x) (M x) (gridTime k (T x)) hor y z)
      hS (fun k => WbMeas.compInt _ (coord k) (fun i =>
        (hfix ((i : ℝ) / (2 : ℝ) ^ k).toNNReal hor y z).some)) ?_⟩
    intro x hx
    filter_upwards [grid_after (hg x hx) (M x) (T x) hor y z] with k hk
    unfold pval
    rw [hk]
  · refine ⟨WbMeas.limW (Fm := fun k x => pval (N x) (M x) 0 (gridTime k (T x)) y z)
      hS (fun k => WbMeas.compInt _ (coord k) (fun i =>
        (hfix 0 ((i : ℝ) / (2 : ℝ) ^ k).toNNReal y z).some)) ?_⟩
    intro x hx
    filter_upwards [(gridPassage (N x) (M x) (hg x hx) (T x) (T x).2 y z).2 0 bot_le]
      with k hk
    rw [Real.toNNReal_coe] at hk
    unfold pval
    rw [hk]

namespace PriceIntProof

/-- Shifting a label can only leave a score in place or move it one site left. -/
lemma finite_shift {F : ℤ → WithBot ℝ} (hF : {y | F y ≠ ⊥}.Finite)
    (lab : ℤ → Option Bool) :
    {y | Exchange.PriceSample.shiftArr F lab y ≠ ⊥}.Finite :=
  (hF.union (hF.preimage (add_left_injective (1 : ℤ)).injOn)).subset support_shiftArr

lemma finite_totals {F : ℤ → WithBot ℝ} (hF : {y | F y ≠ ⊥}.Finite)
    (H : ℤ → WithBot ℝ) : (range fun y => F y + H y).Finite := by
  apply Exchange.PriceIdentity.range_finite_of_support_finite
  exact hF.subset fun y hy h => hy (by rw [h, WithBot.bot_add])

end PriceIntProof

open PriceIntProof

theorem baseAttained : BaseAttained := by
  intro n m hn r hor l bp
  have hf : {y | baseArr n m r hor l bp y ≠ ⊥}.Finite :=
    finite_shift (finite_fArr hn) _
  have hfin := finite_totals hf (hMax n m r)
  have hmax : IsGreatest (range fun y => baseArr n m r hor l bp y + hMax n m r y)
      (baseBot n m r hor l bp) :=
    ⟨(range_nonempty _).csSup_mem hfin, fun _ h => le_csSup hfin.bddAbove h⟩
  refine ⟨hf, hmax, fun hr => ?_⟩
  have hj : dJ n m r hor l l.j ≠ ⊥ := pval_ne_bot_iff.mpr fun h =>
    WithBot.coe_ne_bot (le_bot_iff.mp ((passage_stay hn hr).trans h.le))
  have hF : fArr n m r hor l bp l.j ≠ ⊥ := by
    intro h
    exact ((WbMeas.add_bot_iff _ _).mp ((WbMeas.max_bot_iff _ _).mp h).2).elim
      hj WithBot.coe_ne_bot
  obtain ⟨y, hy⟩ := Exchange.PriceIdentity.F_le_shiftArr_le
    (F := fArr n m r hor l bp) (lab := labAt n m r hor l bp) l.j
  intro hb
  have hz := le_bot_iff.mp ((hmax.2 (mem_range_self y)).trans hb.le)
  exact ((WbMeas.add_bot_iff _ _).mp hz).elim
    (fun h => hF (le_bot_iff.mp (hy.trans h.le))) (hMax_ne_bot hn y)

end TetrominoDeposition.Bar
