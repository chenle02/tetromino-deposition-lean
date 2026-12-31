/- Le Chen. Square V.3. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.MidRead
public import TetrominoDeposition.Sh.AnchorCylinder.Panel
public import TetrominoDeposition.Sh.PanelLayers.Cost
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

namespace Midpoint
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

def bad (n : Counts) (a T v : ℝ) (S : Scales) (M K : ℝ) (z : ℤ) :=
  ∃ p, Bands.EligibleMid a T z (K*S.W T) (S.B (T/M)) n p ∧
    ¬ PanelLayers.RangeCost S v (T/M) M p

lemma cost_tail (hc : AnchorSlabCosts.{u}) (hv : Cuts.Speed.{u} g) (hs : S.Physical g)
    (hk : 1 ≤ K) (hd : 0 < δ) :
    ∃ M : ℝ, 8 ≤ M ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, a+T ≤ 0 → ∀ z : ℤ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
          P.real {ω | bad (N ω) a T (g 0) S M K z} ≤ δ := by
  obtain ⟨M,ho,hM,hm⟩ := ((PanelLayers.ordinary hc hv hs K 1 1 hk zero_lt_one le_rfl).and
    ((eventually_ge_atTop 8).and (eventually_ge_atTop (1/δ)))).exists
  have hpos : 0 < M := by linarith
  have ht : Tendsto (fun T : ℝ => T/M) atTop atTop := tendsto_id.atTop_div_const hpos
  refine ⟨M,hM,?_⟩
  filter_upwards [ht.eventually_ge_atTop S.t₀,ht.eventually_ge_atTop M] with T hs₀ hT
  intro a ha z Ω _ P _ N hN
  have hh := ho _ hs₀ hT a z Ω P N hN
  rw [Real.rpow_neg hpos.le,Real.rpow_one] at hh
  simp only [div_mul_cancel₀ T hpos.ne'] at hh
  refine le_trans (PanelLayers.sample_bound ?_ hh) ?_
  · rintro w ⟨p,⟨hp,hx,hy⟩,he⟩
    have hq := sample_cost (ω := w) (N := N) ha hp (g 0)
    exact ⟨p,hx,hy,hq,fun hr => he (by simpa only [Real.rpow_one] using hr)⟩
  rw [← one_div,div_le_iff₀ hpos,mul_comm]
  exact (div_le_iff₀ hd).mp hm

open Bands

lemma band_cost (hs : S.Physical g) (hM : 8 ≤ M) (hk : 1 ≤ K) (ht : 0 < T)
    {n : Counts} (hp : path n (before a) (after (a+T)) p)
    (hr : PanelLayers.RangeCost S v (T/M) M p) {s : ℝ} (hl : a < s) (hu : s+T/8 < a+T) :
    cost v (cross p s (s+T/8)) ≤ (K+M)*S.B T := by
  have h₁ : p.On none (before s) := by
    refine ⟨.inl rfl,place ?_,place ?_⟩
    all_goals simp only [hp.2.1,hp.2.2,time,Shells.before,after,ofLex_toLex]; linarith
  have h₂ : p.On none (after (s+T/8)) := by
    refine ⟨.inr (.inl rfl),place ?_,place ?_⟩
    all_goals simp only [hp.2.1,hp.2.2,time,Shells.before,after,ofLex_toLex]; linarith
  have hh : T/M ≤ T/8 := div_le_div_of_nonneg_left ht.le (by norm_num) hM
  have he : time (after (s+T/8)) - time (before s) = T/8 := add_sub_cancel_left s _
  have h := (hr _ _ h₁ h₂ (place (by linarith only [he,ht])) (he.symm ▸ hh)).1
  rw [he] at h
  refine (abs_le.mp h).2.trans (mul_le_mul (by linarith) ?_ (hs.pos _ (by positivity)).le
    (by linarith))
  exact hs.mono (by exact show 0 < T/8 by positivity) ht (by linarith)

lemma ready (hs : S.Physical g) (hM : 8 ≤ M) (hk : 1 ≤ K) (ht : 0 < T)
    {n : Counts} {z : ℤ} {d : ℝ}
    (hp : Bands.EligibleMid a T z (K*S.W T) h n p) (hd : h ≤ d)
    (hr : PanelLayers.RangeCost S v (T/M) M p) :
    Ready n a T v ((K+M)*S.B T) d (siteWindow z ((K+M)*S.W T)) p := by
  obtain ⟨⟨hw,ho⟩,hx,_⟩ := hp
  refine ⟨⟨hw,fun q hq hy hz => (ho q hq hy hz).trans (by gcongr)⟩,?_,
    band_cost hs hM hk ht hw hr (by linarith) (by linarith),
    band_cost hs hM hk ht hw hr (by linarith) (by linarith)⟩
  intro c hc
  have hl := hw.1.2.2.1
  have h₁ : p.On none p.first := ⟨hw.1.1,le_rfl,hl⟩
  have he : time p.last - time p.first = T := by
    rw [hw.2.2,hw.2.1]
    exact add_sub_cancel_left a T
  have hb := (hr _ _ h₁ ⟨hw.1.2.1,hl,le_rfl⟩ hl (he.symm ▸
    div_le_self ht.le (show 1 ≤ M by linarith))).2 c _ hc h₁ hc.2 h₁.2
  have hstart : p.start = p.site p.first :=
    congrArg History.start ((CuttingPlanarity.cutting _).2.1 p none hw.1 _ h₁).symm
  rw [he,← hstart] at hb
  change |(p.site c:ℝ) - z| ≤ _
  rw [add_comm K,add_mul]
  exact (abs_sub_le _ (p.start:ℝ) _).trans (add_le_add hb hx)

end Midpoint

end TetrominoDeposition.Sh.AnchorCylinder
