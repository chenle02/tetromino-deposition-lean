/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts
Shells.Selected.{FreshProduct,FreshUnion,FreshRetain,FreshLimit,Expose} for upright payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Order

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Selected hiding Chosen Observed Avoiding Exposure Draw
open Cell (AxisZ)
open Diameter (slab)

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {β : Ω → Cell.Bits} {α : unitInterval}

open scoped ENNReal
variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v : ℝ} {A F : Set AxisZ} {J : Test}

lemma draw_sum (h : MarkedClocks α P N β) (ha : 0 ≤ a) (hT : a+t ≤ T)
    (hL : 0 ≤ L) (ht : (n:ℝ)*L = t)
    {C : (Fin n → Finset ℤ) → Set AxisZ}
    (hc : ∀ i, Reads (Draw T a L site r right i) (C i)) (hA : MeasurableSet A) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    ∑' i, μ (A ∩ C i) ≤ μ A := by
  have hg : MeasurePreserving (stored N β) P (P.map (stored N β)) := ⟨Cell.stored_meas h,rfl⟩
  refine patch_tsum (hg.prod hg) A hA (fun i => A ∩ C i) (fun i => hA.inter (hc i).1)
    (fun _ => inter_subset_left) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_half_ae h),
    Measure.quasiMeasurePreserving_snd.ae (good_half_ae h)] with w hx hy i j hi hj
  obtain ⟨p,hp,hd⟩ := ((hc i).2 _ (hx.axis hy)).mp hi.2
  obtain ⟨q,hq,he⟩ := ((hc j).2 _ (hx.axis hy)).mp hj.2
  exact trace_unique (chosen_slab hp) (chosen_slab hq) (chosen_sites hp hq)
    (fun j => (trace_inside hL ht j).trans (inner_band ha hT)) hd he

lemma alternate_bound (h : MarkedClocks α P N β) (cut : ∀ X, RegularAxis X → Cutting X)
    (ha : 0 ≤ a) (hT : a+t ≤ T) (hL : 0 ≤ L) (ht : (n:ℝ)*L = t)
    (hf : J.fits a t) (hE : Reads (fun X => ∃ p, Passes v a t J X p) E)
    (hA : Observed T a t site r right A) {C : (Fin n → Finset ℤ) → Set AxisZ}
    (hc : ∀ i, Reads (Draw T a L site r right i) (C i)) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    (μ.prod Q) (Alternate a L A E C) ≤ μ A * μ E := by
  dsimp only
  unfold Alternate
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun i =>
    fresh_product h ha hL (hA.1.inter (hc i).1)
      (trace_decreases cut hL ht hA (hc i)) hE.1
      (passing_positive ha hE) (passing_rises cut hf hE)).trans ?_)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (draw_sum h ha hT hL ht hc hA.1) bot_le

lemma fresh_retain (hs : SafePair x y) (hf : GoodHalf f) (ha : 0 ≤ a)
    (hx : ∀ z, ¬ HalfJump x a.toNNReal z) (hy : ∀ z, ¬ HalfJump y a.toNNReal z)
    (hL : 0 ≤ L) {p : History} (hp : Passes v a t J (x,f) p)
    (ho : ∀ u ∈ Ioc a (a+t), OffTrace a L D u (p.site (before u)))
    (hE : Reads (fun X => ∃ p, Passes v a t J X p) E) :
    ((swapBand a L D (x,y)).2,f) ∈ E := by
  classical
  obtain ⟨h,_,hk⟩ := safe_swapBand hs ha hL D
  refine (hE.2 _ (h.2.1.axis hf)).mpr ⟨p,Diameter.splice_persist hp.1 ?_,hp.2⟩
  intro u hu hv e
  have hl : a ≤ u := Prod.Lex.monotone_fst _ _ hu
  have hr : u ≤ a+t := Prod.Lex.monotone_fst _ _ hv
  rcases (ha.trans hl).eq_or_lt with he | hpos
  · rw [← he]
    exact iff_of_false (zero_quiet _ _) (zero_quiet _ _)
  rw [half_launch hpos,half_launch hpos,hk,Real.coe_toNNReal _ hpos.le]
  rcases hl.eq_or_lt with he | hh
  · subst u
    split
    · rfl
    · exact iff_of_false (hx _) (hy _)
  · rw [ite_eq_left (ho u ⟨hh,hr⟩)]

lemma alternate_eventually (hs : SafePair x y) (hf : GoodHalf f) (ha : 0 ≤ a)
    (hx : ∀ z, ¬ HalfJump x a.toNNReal z) (hy : ∀ z, ¬ HalfJump y a.toNNReal z)
    (ht : 0 ≤ t) (hT : a+t ≤ T)
    (hE : Reads (fun X => ∃ p, Passes v a t J X p) E)
    (hF : Reads (Avoiding v T a t site r right J) F)
    {C : ∀ n : ℕ, (Fin n → Finset ℤ) → Set AxisZ}
    (hc : ∀ (n : ℕ) i, Reads (Draw T a (t/n) site r right i) (C n i)) (hw : (x,f) ∈ A ∩ F) :
    ∀ᶠ n : ℕ in atTop, ((x,f),y) ∈ Alternate a (t/n) A E (C n) := by
  have hreg := hs.1.axis hf
  obtain ⟨q,p,hq,hp,h⟩ := (hF.2 _ hreg).mp hw.2
  have hq' := chosen_slab hq
  filter_upwards [fine_actions hreg hp.1.1 hq'.1 h t,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨D,hD⟩ := trace_exists q a (t/n) n
  have h₀ := div_nonneg ht (Nat.cast_nonneg n)
  have he : (n:ℝ)*(t/n) = t := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn'.ne')
  refine mem_iUnion.mpr ⟨D,⟨hw.1,((hc n D).2 _ hreg).mpr ⟨q,hq,hD⟩⟩,?_⟩
  exact fresh_retain hs hf ha hx hy h₀ hp (trace_separated hp.1 hq' h ha hT h₀ he hn hD) hE

lemma fresh_bound (h : MarkedClocks α P N β) (cut : ∀ X, RegularAxis X → Cutting X)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hT : a+t ≤ T)
    (hf : J.fits a t) (hE : Reads (fun X => ∃ p, Passes v a t J X p) E)
    (hF : Reads (Avoiding v T a t site r right J) F) (hA : Observed T a t site r right A) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    μ (A ∩ F) ≤ μ A * μ E := by
  let g := stored N β
  let Q := P.map g
  let μ := Q.prod Q
  have hg : MeasurePreserving g P Q := ⟨Cell.stored_meas h,rfl⟩
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    hg.measurable.aemeasurable).mpr inferInstance
  have hs (n : ℕ) (i : Fin n → Finset ℤ) :=
    draw_reads i T a (t/n) site r right
  choose C hc using hs
  let U (n : ℕ) := Alternate a (t/n) A E (C n)
  have hm (n : ℕ) : MeasurableSet (U n) :=
    alternate_meas _ _ hA.1 hE.1 fun i => (hc n i).1
  have hb : ∀ᶠ n : ℕ in atTop, (μ.prod Q) (U n) ≤ μ A * μ E := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact alternate_bound h cut ha hT (div_nonneg ht (Nat.cast_nonneg n))
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')) hf hE hA (hc n)
  have hk : MeasurePreserving (Prod.map Prod.fst id) ((P.prod P).prod P) (P.prod P) :=
    measurePreserving_fst.prod (MeasurePreserving.id P)
  have H : MeasurePreserving Prod.fst (μ.prod Q) μ := measurePreserving_fst
  have HP : MeasurePreserving Prod.fst ((P.prod P).prod P) (P.prod P) := measurePreserving_fst
  change μ (A ∩ F) ≤ _
  rw [← H.measure_preimage (hA.1.inter hF.1).nullMeasurableSet]
  refine patch_limit ((hg.prod hg).prod hg) _ (measurable_fst (hA.1.inter hF.1)) U hm _ hb ?_
  have hu := half_quiet_ae h a.toNNReal
  filter_upwards [hk.quasiMeasurePreserving.ae (safe_pair_ae h),
    HP.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (good_half_ae h)),
    HP.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hu),
    Measure.quasiMeasurePreserving_snd.ae hu] with w hw hq hx hy h₀
  exact alternate_eventually hw hq ha hx hy ht hT hE hF hc h₀

/-- Integrate separately on every event selecting one test. Neither
the existence of disjoint paths nor any good event is conditioned on. -/
theorem exposure (h : MarkedClocks α P N β) (cut : ∀ X, RegularAxis X → Cutting X)
    (v : ℝ) : Exposure ((P.map (stored N β)).prod (P.map (stored N β))) v := by
  intro T _ m _ site r right a t ha ht hT ι _ J hj
  choose E he using fun i => passing_reads (J i) v a t
  choose F hf using fun i => avoiding_reads (J i) v site r right (inner_band ha hT)
  refine ⟨E,F,fun i => ⟨he i,hf i⟩,fun A hA _ => ?_⟩
  exact (measure_iUnion_le _).trans (tsum_le_tsum fun i =>
    fresh_bound h cut ha ht hT (hj i) (he i) (hf i) (hA i))

end TetrominoDeposition.Sh.Upright.Trace
