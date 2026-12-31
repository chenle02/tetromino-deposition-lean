/-
Le Chen. One test on the marked clocks of a box makes the routes
in the box short, both for the old clocks and for the clocks after a redraw of a smaller box.
Book, Chapter 19, L:mix-redraw and the first paragraph of the proof of L:mix-a14.
-/
module

public import TetrominoDeposition.Mix.BoxRedrawPair
public import TetrominoDeposition.Mix.LocalClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField Tag clocksOf field_paths clocks_meas)
open Cell.BoxRedraw Cell.Competition

variable {d R W q : ℝ} {n : Counts} {w : Noise} {a b t : Time} {e : Bool} {x y : ℤ} {c : List ℤ}

/-- A path with the reward d for a stay is a path without reward. The two rewards differ by at
most d for each step. -/
lemma NoiseRoute.free (hd : 0 ≤ d) (h : NoiseRoute d n w a e t x c y q) :
    ∃ q', NoiseRoute 0 n w a e t x c y q' ∧ q' ≤ q ∧ q ≤ q' + d * c.length := by
  induction h with
  | stop no => exact ⟨_,.stop no,le_rfl,by simp⟩
  | step hu hit last hc tail ih =>
    obtain ⟨q',h1,h2,h3⟩ := ih
    refine ⟨_,.step hu hit last hc h1,?_,?_⟩
    · split_ifs <;> linarith
    · rw [List.length_cons]
      push_cast
      split_ifs <;> linarith

/-- The test of `RedrawBound` bounds the routes with rewards, down to the bottom of the box. -/
lemma RedrawTest.calm {Y : Finset ℤ} (h : RedrawTest R a b Y n w) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hx : x ∈ Y) (ht : t ∈ Icc a b) (k : NoiseRoute d n w a e t x c y q) :
    |(y:ℝ) - x| ≤ 50 * R ∧ |q| ≤ 50 * R := by
  obtain ⟨q',k',h1,h2⟩ := k.free hd
  obtain ⟨a1,a2,a3⟩ := h x hx t ht a ⟨le_rfl,ht.1⟩ e c y q' k'
  have h0 : (0:ℝ) ≤ c.length := Nat.cast_nonneg _
  have h3 : d * c.length ≤ c.length := mul_le_of_le_one_left h0 hd1
  have h4 := abs_le.1 a3
  exact ⟨a2.trans (by linarith),abs_le.2 ⟨by linarith,by linarith⟩⟩

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- A redrawn count starts at zero and does not decrease. -/
lemma boxRedraw_path {Z : Set ℤ} (hab : a ≤ b) {x y : ClockField}
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) (hy : ∀ p, y p 0 = 0 ∧ Monotone (y p)) (p : Tag) :
    boxRedraw X Z a b x y p 0 = 0 ∧ Monotone (boxRedraw X Z a b x y p) := by
  have h := phys_mono X hab
  by_cases hp : p.1 ∈ Z
  · constructor
    · rw [boxRedraw, redraw_on h (hx p).1 hp, min_eq_left zero_le, min_eq_left zero_le,
        max_eq_left zero_le, max_eq_right zero_le, (hx p).1]
      omega
    · intro s t hst
      rw [boxRedraw, redraw_on h (hx p).1 hp, redraw_on h (hx p).1 hp]
      have h1 := (hx p).2 (min_le_min_right (X.physical a) hst)
      have h2 := (hy p).2 (max_le_max_left (X.physical a) (min_le_min_right (X.physical b) hst))
      have h3 := (hx p).2 (max_le_max_right (X.physical b) hst)
      omega
  · constructor
    · rw [boxRedraw, redraw_off (hx p).1 hp, (hx p).1]
    · intro s t hst
      rw [boxRedraw, redraw_off (hx p).1 hp, redraw_off (hx p).1 hp]
      exact (hx p).2 hst

/-- **The test of the routes for both fields.** Outside one event of the marked clocks in the box,
the routes from Y pass the test of `RedrawBound`. This holds for the old clocks, and for the
clocks after a redraw of the sites within W of x₀. -/
theorem calm_test (hR : 1 ≤ R) (hab : a ≤ b) (hT : (b:ℝ) - a ≤ 2 * R) (Y : Finset ℤ) (x₀ : ℤ)
    (W : ℝ) : ∃ F : Set (nearSites R Y → Time → ℕ × ℝ), MeasurableSet F ∧
      X.law {ω | clocksOf X.N X.B ω ∈ boxTest X (nearSites R Y) a b F} ≤
        ENNReal.ofReal (6 * Y.card * Real.exp (-3 * R)) ∧
      (∀ᵐ ω ∂X.law, clocksOf X.N X.B ω ∉ boxTest X (nearSites R Y) a b F →
        RedrawTest R a b Y (fieldE X (clocksOf X.N X.B ω)) (fieldS X (clocksOf X.N X.B ω))) ∧
      ∀ᵐ w ∂(X.law.prod X.law),
        let x' := boxRedraw X (slabSites x₀ W) a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2)
        x' ∉ boxTest X (nearSites R Y) a b F →
          RedrawTest R a b Y (fieldE X x') (fieldS X x') := by
  let Z := slabSites x₀ W
  let V := nearSites R Y
  have h := (Bridge.noise_law X).toStickyNoise
  have hm : Measurable fun ω => (eClocks X ω,sNoise X ω) := h.clocks.1.prodMk h.measurable
  have h1 : StickyNoise (X.law.prod X.law) (fun w => eClocks X w.1) (fun w => sNoise X w.1) :=
    (sticky_through measurePreserving_fst h.clocks.1 h.measurable h.clocks.2.1 h.cadlag).2 h
  have h2 : StickyNoise (X.law.prod X.law) (fun w => eClocks X w.2) (fun w => sNoise X w.2) :=
    (sticky_through measurePreserving_snd h.clocks.1 h.measurable h.clocks.2.1 h.cadlag).2 h
  have hi : IndepFun (fun w : S × S => (eClocks X w.1,sNoise X w.1))
      (fun w : S × S => (eClocks X w.2,sNoise X w.2)) (X.law.prod X.law) := indepFun_prod hm hm
  have h3 := swap_sticky (Z := Z) hab hi h1 h2
  obtain ⟨K₁,m₁,s₁,b₁⟩ := redraw_event (Y := Y) h hR hab hT
  obtain ⟨K₂,m₂,s₂,b₂⟩ := redraw_event (Y := Y) h3 hR hab hT
  have paths := field_paths X.clocks
  have two : ∀ᵐ w ∂(X.law.prod X.law),
      let x' := boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2)
      fieldE X x' = swapCounts Z a b (eClocks X w.1) (eClocks X w.2) ∧
      fieldS X x' = swapNoise Z a b (sNoise X w.1) (sNoise X w.2) ∧
      boxRead X V a b (Cell.region (strip V (X.physical a) (X.physical b)) x') =
        boxInput (fun w => swapCounts Z a b (eClocks X w.1) (eClocks X w.2))
          (fun w => swapNoise Z a b (sNoise X w.1) (sNoise X w.2)) V a b w := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae paths,
      Measure.quasiMeasurePreserving_snd.ae paths] with w p1 p2
    have e1 := fieldE_redraw X (Z := Z) hab p1 (clocksOf X.N X.B w.2)
    have e2 := fieldS_redraw X (Z := Z) hab p1 p2
    refine ⟨e1,e2,?_⟩
    rw [boxRead_field X hab (boxRedraw_path X hab p1 p2)]
    unfold boxInput
    rw [e1, e2]
    rfl
  have c₂ : X.law {ω | clocksOf X.N X.B ω ∈ boxTest X V a b K₂} ≤
      ENNReal.ofReal (3 * Y.card * Real.exp (-3 * R)) := by
    rw [← redraw_prob X.clocks Z (phys_mono X hab)
      (Cell.SpatialTest.IsLocal.measurableSet (boxTest_local X m₂))]
    refine (measure_mono_ae ?_).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 b₂)
    filter_upwards [two] with w hw hK
    have hK' : boxRead X V a b (Cell.region (strip V (X.physical a) (X.physical b))
      (boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2))) ∈ K₂ := hK
    rw [hw.2.2] at hK'
    exact hK'
  have c₁ : X.law {ω | clocksOf X.N X.B ω ∈ boxTest X V a b K₁} ≤
      ENNReal.ofReal (3 * Y.card * Real.exp (-3 * R)) := by
    refine (measure_mono_ae ?_).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 b₁)
    filter_upwards [box_local X V hab] with ω hω hK
    exact (hω K₁).1 hK
  refine ⟨K₁ ∪ K₂,m₁.union m₂,?_,?_,?_⟩
  · refine (measure_union_le {ω | clocksOf X.N X.B ω ∈ boxTest X V a b K₁}
      {ω | clocksOf X.N X.B ω ∈ boxTest X V a b K₂}).trans ((add_le_add c₁ c₂).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · filter_upwards [s₁, box_local X V hab] with ω h4 h5 h6
    by_contra h7
    exact h6 (Or.inl ((h5 K₁).2 (h4 h7)))
  · filter_upwards [s₂, two] with w h4 h5 x' h6
    by_contra h7
    rw [h5.1, h5.2.1] at h7
    refine h6 (Or.inr ?_)
    change boxRead X V a b (Cell.region _ x') ∈ K₂
    rw [h5.2.2]
    exact h4 h7

end TetrominoDeposition.Mix
