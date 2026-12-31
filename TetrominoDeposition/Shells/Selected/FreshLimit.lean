/-
Le Chen. Pass to fine meshes on the original samples without conditioning on a good event.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.FreshRetain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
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

lemma fresh_bound (h : MarkedClocks α P N β) (cut : ∀ X, RegularAxis X → Cutting X)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hT : a+t ≤ T)
    (hf : J.fits a t) (hE : Reads (fun X => ∃ p, J.passes v a t X p) E)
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

end TetrominoDeposition.Shells.Selected
