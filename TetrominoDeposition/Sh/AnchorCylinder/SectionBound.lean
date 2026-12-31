/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Integrate
public import TetrominoDeposition.Sh.AnchorCylinder.PieceRead
public import TetrominoDeposition.Sh.AnchorCylinder.Budget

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

open LocalPrice Observe

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {Q : Box} {k : ℕ} {σ w τ : ℝ} {U : Set Counts}

def start (Q : Box) (k : ℕ) (i : Fin k) := edge Q k i - Q.d.T

lemma substrip (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b) (hk : 2400 < k) (i : Fin k) :
    low Q ≤ high Q ∧ high Q ≤ 0 ∧
    start Q k i ≤ start Q k i + step Q k ∧ start Q k i + step Q k ≤ 0 ∧
    Icc (start Q k i) (start Q k i + step Q k) ⊆ Icc (low Q) (high Q) := by
  obtain ⟨ha,hb,_⟩ := faces hr hk i
  have h₁ := (abs_le.mp ha.2).1
  have h₂ := (abs_le.mp hb.2).2
  change _ ≤ edge Q k i - Q.d.T + Q.d.T - Q.b.1 at h₁
  change edge Q k i + step Q k - Q.d.T + Q.d.T - Q.b.1 ≤ _ at h₂
  have h₃ := (partition hr hk).1
  unfold low high start
  refine ⟨?_,?_,?_,?_,Icc_subset_Icc ?_ ?_⟩ <;> linarith only [h₁,h₂,h₃,hz.2,hr]

/-- Test failure on a single piece after first excluding the common
exception. The latter is paid once in the full-strip estimate. -/
lemma piece_bound (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b) (hk : 2400 < k)
    (hc : Clocks P N) (hU : MeasurableSet U) (j : Bool × Fin k)
    (hpiece : ∀ m : Counts, good m →
      ∃ E : Set Ω, P E ≤ ENNReal.ofReal (τ/(4*k)) ∧ ∀ y ∉ E, ∀ n,
        Splice n m (N y) (start Q k j.2) (start Q k j.2 + step Q k) →
          n ∉ U → ¬ PieceFail Q n σ w k j) :
    ∀ᵐ x ∂P, P {y | fullStrip Q N (x,y) ∈ pieceEvent Q σ w k j \ U} ≤
      ENNReal.ofReal (τ/(4*k)) := by
  obtain ⟨hl,hr',hs,ht,hi⟩ := substrip hr hz hk j.2
  refine in_strip hc hl hr' hs ht hi ((pieceEvent_meas _ _ _ _ _).diff hU) ?_
  intro m hm
  obtain ⟨E,he,ho⟩ := hpiece m hm
  exact ⟨E,he,fun y hy n hn h => ho y hy n hn h.2 ((pieceEvent_iff hr hz hk hn.1).mp h.1)⟩

lemma full_bound (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b) (hk : 2400 < k)
    (hτ : 0 < τ) (hc : Clocks P N) (hU : MeasurableSet U)
    (hu : P {x | N x ∈ U} ≤ ENNReal.ofReal (τ/2))
    (hlocal : ∀ n m f, Splice n m f (low Q) (high Q) → n ∈ U → f ∈ U)
    (hpiece : ∀ j : Bool × Fin k, ∀ m : Counts, good m →
      ∃ E : Set Ω, P E ≤ ENNReal.ofReal (τ/(4*k)) ∧ ∀ y ∉ E, ∀ n,
        Splice n m (N y) (start Q k j.2) (start Q k j.2 + step Q k) →
          n ∉ U → ¬ PieceFail Q n σ w k j) :
    ∀ᵐ x ∂P, ∃ H : Set Ω, MeasurableSet H ∧ P H ≤ ENNReal.ofReal τ ∧
      ∀ y ∉ H, ∃ n ∈ (event Q σ w)ᶜ, Q.Filled (N x) (N y) n := by
  filter_upwards [(fillings hc hr hz).2.2,
    ae_all_iff.mpr fun j => piece_bound hr hz hk hc hU j (hpiece j)] with x hx hpieces
  let E := fun j => {y | fullStrip Q N (x,y) ∈ pieceEvent Q σ w k j \ U}
  let V := {y | N y ∈ U} ∪ ⋃ j, E j
  let B := {y | ¬∃ n ∈ (event Q σ w)ᶜ, Q.Filled (N x) (N y) n}
  have hv : P V ≤ ENNReal.ofReal τ := exception_bound (by omega : 0 < k) hτ hu hpieces
  have hsub : B ≤ᵐ[P] V := by
    filter_upwards [hx] with y hy
    obtain ⟨n,hfill,hf,he⟩ := hy
    intro hb
    have hn : n ∈ event Q σ w := by
      by_contra h
      exact hb ⟨n,h,hfill⟩
    obtain ⟨j,hj⟩ := fail_cover hr hk ((event_iff hr hz hfill.1).mp hn)
    by_cases h : fullStrip Q N (x,y) ∈ U
    · exact .inl (hlocal _ _ _ hf h)
    exact .inr (mem_iUnion.mpr ⟨j,(pieceEvent_iff hr hz hk hf.1).mpr
      (he.piece hfill.1 hf.1 hj),h⟩)
  refine ⟨toMeasurable P B,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measure_toMeasurable]
    exact (measure_mono_ae hsub).trans hv
  exact fun y hy => by_contra fun h => hy (subset_toMeasurable P B h)

end TetrominoDeposition.Sh.AnchorCylinder
