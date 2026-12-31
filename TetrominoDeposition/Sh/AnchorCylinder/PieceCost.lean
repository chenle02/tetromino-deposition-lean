/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.GuardRead
public import TetrominoDeposition.Sh.PanelLayers.Cost
public import TetrominoDeposition.Sh.PanelLayers.Law
public import TetrominoDeposition.Shells.Variables.Extrema

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace Exit
open LocalPrice
variable {K M T v h a δ : ℝ} {S : Scales} {g : ℝ → ℝ} {p : History}

lemma sample_cost {Ω : Type*} {N : Ω → Counts} {ω : Ω × Ω}
    (ha : a+T ≤ 0) (hp : Bands.Own (N ω.2) (before a) (after (a+T)) h p) (v : ℝ) :
    PanelLayers.Near (PanelBands.sample N ω) (before a) (after (a+T)) v h p := by
  have hw := (PanelBands.sample_across (N := N) (w := ω) ha).mpr hp.1
  refine ⟨hw,?_⟩
  intro q hq hx hy
  have he := hp.2 q ((PanelBands.sample_across ha).mp hq) hx hy
  rw [SlabCost.cost,SlabCost.cost,History.duration,History.duration,hw.2.1,hw.2.2,hq.2.1,hq.2.2]
  linarith only [he]

lemma whole_cost {s : ℝ} {X : Cell.AxisZ}
    (hp : p.Across X none (before a) (after (a+T))) (ht : s ≤ T)
    (hr : PanelLayers.RangeCost S v s M p) : cost v p ≤ M*S.B T := by
  have hq := hp.1.2.2.1
  have he : time p.last - time p.first = T := by
    rw [hp.2.2,hp.2.1]
    exact add_sub_cancel_left a T
  have hh := (hr p.first p.last ⟨hp.1.1,le_rfl,hq⟩ ⟨hp.1.2.1,hq,le_rfl⟩
    hq (he.symm ▸ ht)).1
  rw [Variables.full_cut hp.1,he] at hh
  exact (abs_le.mp hh).2

def Expensive (n : Counts) (a T v h d : ℝ) (I : Set ℤ) :=
  ∃ p : History, p.start ∈ I ∧ p.finish ∈ I ∧
    Bands.Own n (before a) (after (a+T)) h p ∧ d < cost v p

lemma cost_tail (hc : AnchorSlabCosts.{u}) (hv : Cuts.Speed.{u} g) (hs : S.Physical g)
    (hk : 1 ≤ K) (hd : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, a+T ≤ 0 → ∀ z : ℤ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
          P.real {ω | Expensive (N ω) a T (g 0) (S.B (T/M)) (M*S.B T)
            (siteWindow z (K*S.W T))} ≤ δ := by
  obtain ⟨M,ho,hM,hm⟩ := ((PanelLayers.ordinary hc hv hs K 1 1 hk zero_lt_one le_rfl).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop (1/δ)))).exists
  have hpos := zero_lt_one.trans_le hM
  have ht : Tendsto (fun T : ℝ => T/M) atTop atTop := tendsto_id.atTop_div_const hpos
  refine ⟨M,hM,?_⟩
  filter_upwards [ht.eventually_ge_atTop S.t₀,ht.eventually_ge_atTop M,
    eventually_gt_atTop 0] with T hs₀ hT hT'
  intro a ha z Ω _ P _ N hN
  have hh := ho _ hs₀ hT a z Ω P N hN
  rw [Real.rpow_neg hpos.le,Real.rpow_one] at hh
  simp only [div_mul_cancel₀ T hpos.ne'] at hh
  refine le_trans (PanelLayers.sample_bound ?_ hh) ?_
  · rintro w ⟨p,hx,hy,hp,he⟩
    have hq := sample_cost (ω := w) (N := N) ha hp (g 0)
    exact ⟨p,hx,hy,hq,fun hr => he.not_ge (whole_cost hq.1 (div_le_self hT'.le hM) hr)⟩
  rw [← one_div,div_le_iff₀ hpos,mul_comm]
  exact (div_le_iff₀ hd).mp hm

end Exit

end TetrominoDeposition.Sh.AnchorCylinder
