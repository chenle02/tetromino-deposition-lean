/-
Le Chen. The weight of a changed near site. It counts contact at the
larger allowance when all winners of one of the two sources are close to the site, so its sum
over the sites is a multiple of the chance of contact. Book, Chapter 19, L:mix-pair, the far
sites.
-/
module

public import TetrominoDeposition.Mix.LateWins
public import TetrominoDeposition.Mix.SiteSwap
public import TetrominoDeposition.Mix.FailedAssembly

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r : Time} {m : ℕ}

/-- The fields with contact at the cut r. -/
def contactField (T r : Time) (m : ℕ) (p : ℤ) (h : ℝ) : Set ClockField :=
  ⋃ k, touchField X T r m p k h

lemma contactField_meas (T r : Time) (m : ℕ) (p : ℤ) (h : ℝ) :
    MeasurableSet (contactField X T r m p h) :=
  MeasurableSet.iUnion fun k => touchField_meas X T r m p k h

variable {X} in
lemma contact_iff {x : ClockField} (hx : FieldReads X x) (hr : r ≤ T) (hm : 1 ≤ m) (p : ℤ) (h : ℝ) :
    x ∈ contactField X T r m p h ↔
      PathContact X.d (fieldE X x) (fieldS X x) T r m (X.d * p) h := by
  rw [contactField, mem_iUnion]
  exact ⟨fun ⟨k,hk⟩ => ((hx T r hr m hm p k h).1 hk).2,
    fun hc => ⟨_,(hx T r hr m hm p _ h).2 ⟨rfl,hc⟩⟩⟩

/-- The weight of the site i: contact, and all winners of the source 0 or of the source m lie
within D of i. -/
def lateWeight (T r : Time) (m : ℕ) (p : ℤ) (h : ℝ) (D : ℕ) (i : ℤ) (x : ClockField) : ℝ≥0∞ :=
  (contactField X T r m p h).indicator 1 x *
    ((winnersAt X T r 0 D i).indicator 1 x + (winnersAt X T r m D i).indicator 1 x)

lemma lateWeight_meas (T r : Time) (m : ℕ) (p : ℤ) (h : ℝ) (D : ℕ) (i : ℤ) :
    Measurable (lateWeight X T r m p h D i) :=
  (measurable_one.indicator (contactField_meas X T r m p h)).mul
    ((measurable_one.indicator (winnersAt_meas X T r 0 D i)).add
      (measurable_one.indicator (winnersAt_meas X T r m D i)))

variable {X} in
lemma one_le_weight {p : ℤ} {h : ℝ} {D : ℕ} {i : ℤ} {x : ClockField}
    (hc : x ∈ contactField X T r m p h)
    (hw : x ∈ winnersAt X T r 0 D i ∨ x ∈ winnersAt X T r m D i) :
    1 ≤ lateWeight X T r m p h D i x := by
  unfold lateWeight
  rw [indicator_of_mem hc, Pi.one_apply, one_mul]
  rcases hw with hw | hw
  · rw [indicator_of_mem hw]; exact le_self_add
  · rw [indicator_of_mem hw]; exact le_add_self

/-- **The sum over the sites.** -/
lemma lateWeight_sum (hr : r ≤ T) (hm : 1 ≤ m) (p : ℤ) (h : ℝ) (D : ℕ) :
    ∑' i : ℤ, ∫⁻ ω, lateWeight X T r m p h D i (clocksOf X.N X.B ω) ∂X.law ≤
      (2 * (2 * D + 1) : ℕ) * X.law (touches X T r m p h) := by
  have mc := Cell.clocks_meas X.clocks
  rw [← lintegral_tsum (f := fun (i : ℤ) ω => lateWeight X T r m p h D i (clocksOf X.N X.B ω))
    fun i => ((lateWeight_meas X T r m p h D i).comp mc).aemeasurable]
  calc _ ≤ ∫⁻ ω, (2 * (2 * D + 1) : ℕ) *
          (contactField X T r m p h).indicator (1 : ClockField → ℝ≥0∞) (clocksOf X.N X.B ω)
            ∂X.law := by
        refine lintegral_mono fun ω => ?_
        simp only [lateWeight]
        rw [ENNReal.tsum_mul_left, tsum_add, mul_comm]
        refine mul_le_mul_left ((add_le_add (winnersAt_sum X T r 0 D _)
          (winnersAt_sum X T r m D _)).trans_eq ?_) _
        push_cast
        ring
    _ = (2 * (2 * D + 1) : ℕ) * X.law {ω | clocksOf X.N X.B ω ∈ contactField X T r m p h} := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
        exact congrArg _ (lintegral_event mc (contactField_meas X T r m p h))
    _ ≤ _ := by
        refine mul_le_mul_right (measure_mono_ae ?_) _
        filter_upwards [reads_all X, touchPaths S X] with ω h1 h2 hω
        exact ((h2 T r hr m p).2 h).1.2 ((contact_iff h1 hr hm p h).1 hω)

/-- The near sites within D of the change of colour cost at most 2 D + 1 contacts. -/
lemma near_close (hr : r ≤ T) (hm : 1 ≤ m) (p : ℤ) (h : ℝ) (D : ℕ) :
    ∑' i : ℤ, X.law {ω | clocksOf X.N X.B ω ∈ nearField X T r m p h i ∧
        |pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p) - i| ≤ (D:ℤ)} ≤
      (2 * D + 1 : ℕ) * X.law (touches X T r m p h) := by
  let J := Finset.Icc (-(D:ℤ)) D
  let E : ℤ → Set S := fun k => {ω | clocksOf X.N X.B ω ∈ touchField X T r m p k h}
  calc _ ≤ ∑' i : ℤ, ∑ j ∈ J, X.law (E (i + j)) := by
        refine tsum_le_tsum fun i => (measure_mono_ae ?_).trans (measure_biUnion_finset_le J _)
        filter_upwards [reads_all X, near_reads X] with ω h1 h2 hω
        have hc := ((h2 T r hr m hm p h i).1 hω.1).1
        refine mem_iUnion₂.2 ⟨pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p) - i,
          Finset.mem_Icc.2 (abs_le.1 hω.2),?_⟩
        exact (h1 T r hr m hm p _ h).2 ⟨(add_sub_cancel _ _).symm,hc⟩
    _ = ∑ j ∈ J, ∑' i : ℤ, X.law (E (i + j)) :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ ≤ ∑ _j ∈ J, X.law (touches X T r m p h) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact ((Equiv.addRight j).tsum_eq fun k => X.law (E k)).trans_le (touch_parts X hr hm p h)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
        congr 2
        omega

end TetrominoDeposition.Mix
