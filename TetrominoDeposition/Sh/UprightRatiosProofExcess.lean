/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Transfer the two-age
estimate across clocks and translated windows. Adapted from Cell.PhysicalExcess modules
Transfer and Closure.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofSelect
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Excess

open Cell Endgame Function Cell.PhysicalExcess Cell.PhysicalScaleRatio Gaussian
open scoped ENNReal

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}
  {v b z L D e : ℝ} {w l : Time}

lemma test_ae (hm : Clocks P N) (hb : 0 < b) :
    excessSet N v b w l z L D e =ᵐ[P]
      {ω | resumeAt w (N ω, Upright.M) ∈ test v b l z L D e} := by
  filter_upwards [search_event hm] with ω hω
  have hg := (((markedRestart.{0}).1 w).2 (N ω) hω.1 Upright.M).1
  constructor
  · rintro ⟨x,y,q,hq,hy,hu,hd⟩
    exact ⟨x,y,q,(probe_iff hg).mpr
      ⟨q,(weightsAt_resume_zero hω.1 w l x y q).mpr hq,le_rfl⟩,hy,hu,hd⟩
  · rintro ⟨x,y,q,hq,hy,hu,hd⟩
    obtain ⟨k,hk,hqk⟩ := (probe_iff hg).mp hq
    exact ⟨x,y,k,(weightsAt_resume_zero hω.1 w l x y k).mp hk,hy,
      hu.trans (div_le_div_of_nonneg_right
        (sub_le_sub (Int.cast_le.mpr hqk) le_rfl) hb.le),hd⟩

/-- Choose the ages using just one model. Only at the end change the model
and translate the physical slab. The real centre remains arbitrary. -/
lemma transfer {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {A : S → Counts}
    (hm : Clocks P N) (ha : Clocks Q A) (hb : 0 < b) :
    NullMeasurableSet (excessSet N v b w l z L D e) P ∧
    P.real (excessSet N v b w l z L D e) =
      Q.real (excessSet A v b 0 l z L D e) := by
  have ht := test_meas v b l z L D e
  have he := test_ae (w := w) (l := l) (v := v) (z := z) (L := L) (D := D) (e := e) hm hb
  have hrec := (measurable_resumeAt w).comp (hm.1.prodMk (measurable_const (a := Upright.M)))
  refine ⟨(hrec ht).nullMeasurableSet.congr he.symm, ?_⟩
  have hid : IdentDistrib N A P Q := independent_family hm.2.2.1 ha.2.2.1 (fun _ => hm.1.eval)
    (fun _ => ha.1.eval) (fun i => site_law hm ha i i)
  have hi := hid.comp (measurable_id.prodMk (measurable_const (a := Upright.M)))
  have hr := (record_resume hm w).trans (hi.trans (record_resume ha 0).symm)
  rw [measureReal_def, measureReal_def, measure_congr he, measure_congr (test_ae ha hb)]
  exact congrArg ENNReal.toReal (hr.measure_mem_eq ht)

end

/-- The two deterministic ages work on every clock space and after
every deterministic cut. -/
theorem ages.{u} {v B : ℝ → ℝ} (data : Data.{u} v B) (hno : ¬ StrictDrop B) :
    ∀ (d₀ : ℕ) (L D e ε ρ T : ℝ),
      0 < L → 0 < D → 0 < e → 0 < ε → 0 < ρ → ρ < 1 →
      ∃ t s : Time, max 1 T ≤ (s : ℝ) ∧ (t : ℝ) = 4 ^ d₀ * (s : ℝ) ∧
        1 / 4 ^ d₀ ≤ (B (s : ℝ)) ^ 2 / (B (t : ℝ)) ^ 2 ∧
        (B (s : ℝ)) ^ 2 / (B (t : ℝ)) ^ 2 ≤ (1 + ρ) / 4 ^ d₀ ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∀ l : Time, l = t ∨ l = s → ∀ (w : Time) (z : ℝ),
            let E := excessSet N (v 0) (B (l : ℝ)) w l z L D e
            NullMeasurableSet E P ∧ P.real E ≤ ε := by
  intro d₀ L D e ε ρ T hl hd he hε hρ hρ'
  obtain ⟨S,_,Q,_,A,_,hA⟩ := bits_exist.{u} 1
  have hB := data.scale
  obtain ⟨t,s,hs,ht,hw,hw',ho⟩ := on_model hA.1 data hno
    d₀ T hl hd he hε hρ hρ'
  refine ⟨t,s,hs,ht,hw,hw',?_⟩
  intro Ω _ P _ N hm l hsel w z
  have hs₀ := zero_lt_one.trans_le ((le_max_left _ _).trans hs)
  have hpos : 0 < (l:ℝ) := by
    rcases hsel with rfl|rfl
    · rw [ht]
      positivity
    · exact hs₀
  obtain ⟨hn,heq⟩ := transfer (v := v 0) (w := w) (l := l) (z := z) (L := L)
    (D := D) (e := e) hm hA.1 (hB.1 _ hpos)
  exact ⟨hn, heq.trans_le (ho l hsel z)⟩

end Excess

end TetrominoDeposition.Sh.Upright.Ratios
