/-
Le Chen. A redraw of the marked clocks in a box gives two inputs of
the sticky layer that differ in the box only. With the tests of the two inputs this is a
`BoxPair`, and a contact is kept.
-/
module

public import TetrominoDeposition.Mix.BoxField
public import TetrominoDeposition.Mix.ReplaceBox
public import TetrominoDeposition.Mix.SlabSwap
public import TetrominoDeposition.Mix.BridgeNoise
public import TetrominoDeposition.Mix.LocalNoJump

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField Tag clocksOf field_paths)
open Cell.BoxRedraw

/-- A redrawn count plus the old increment in the box is the old count plus the new increment. -/
lemma redraw_count {f g : Time → ℕ} (hf : Monotone f) {a s : Time} (has : a ≤ s) (t : Time) :
    f (min t a) + (g (max a (min t s)) - g a) + (f (max t s) - f s) +
        (f (max a (min t s)) - f a) = f t + (g (max a (min t s)) - g a) := by
  rcases le_total t a with h | h
  · rw [min_eq_left h, min_eq_left (h.trans has), max_eq_left h, max_eq_right (h.trans has)]
    omega
  · rcases le_total t s with h' | h'
    · rw [min_eq_right h, min_eq_left h', max_eq_right h, max_eq_right h']
      have := hf h
      omega
    · rw [min_eq_right h, min_eq_right h', max_eq_right has, max_eq_left h']
      have := hf has
      have := hf h'
      omega

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {A a b r t T : Time} {Z : Set ℤ}

/-- The field with the marked clocks of the sticky box Z × (a,b] taken from y. -/
def boxRedraw (Z : Set ℤ) (a b : Time) (x y : ClockField) : ClockField :=
  redraw Z (X.physical a) (X.physical b) x y

lemma physical_clamp (hab : a ≤ b) (t : Time) : X.physical (clampTime a b t) =
    max (X.physical a) (min (X.physical t) (X.physical b)) := by
  have hφ : Monotone fun t : Time => X.physical t := fun _ _ h => phys_mono X h
  have e : clampTime a b t = max a (min t b) := by
    rw [max_min_distrib_left, max_eq_right hab]
    rfl
  rw [e]
  exact hφ.map_max.trans (congrArg _ hφ.map_min)

/-- At a site of the box, in terms of the old count and the two increments. -/
lemma boxRedraw_on (hab : a ≤ b) {x : ClockField} (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p))
    (y : ClockField) {p : Tag} (hp : p.1 ∈ Z) (t : Time) :
    boxRedraw X Z a b x y p (X.physical t) +
        (x p (X.physical (clampTime a b t)) - x p (X.physical a)) =
      x p (X.physical t) + (y p (X.physical (clampTime a b t)) - y p (X.physical a)) := by
  have h := phys_mono X hab
  rw [boxRedraw, redraw_on h (hx p).1 hp, physical_clamp X hab]
  exact redraw_count (hx p).2 h _

lemma fieldE_redraw (hab : a ≤ b) {x : ClockField} (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p))
    (y : ClockField) : fieldE X (boxRedraw X Z a b x y) =
      swapCounts Z a b (fieldE X x) (fieldE X y) := by
  funext z t
  unfold swapCounts fieldE
  split_ifs with hz
  · have := boxRedraw_on X hab hx y (p := (z,true)) hz t
    omega
  · exact redraw_off (hx _).1 hz y _

lemma fieldS_redraw (hab : a ≤ b) {x y : ClockField} (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p))
    (hy : ∀ p, y p 0 = 0 ∧ Monotone (y p)) : fieldS X (boxRedraw X Z a b x y) =
      swapNoise Z a b (fieldS X x) (fieldS X y) := by
  funext z t
  unfold swapNoise fieldS
  split_ifs with hz
  · have h := boxRedraw_on X hab hx y (p := (z,false)) hz t
    have hc := phys_mono X (clamp_mem hab t).1
    have h' := congrArg (fun n : ℕ => (n:ℝ)) h
    simp only [Nat.cast_add] at h'
    rw [Nat.cast_sub ((hx _).2 hc), Nat.cast_sub ((hy _).2 hc)] at h'
    linear_combination X.d * h'
  · rw [boxRedraw, redraw_off (hx _).1 hz]

/-- **A redraw of a box.** Almost surely both inputs are good, have càdlàg noise and agree
outside the box. -/
theorem redraw_same (hab : a ≤ b) (x₀ : ℤ) (W : ℝ) : ∀ᵐ w ∂(X.law.prod X.law),
    let x := clocksOf X.N X.B w.1
    let x' := boxRedraw X (slabSites x₀ W) a b x (clocksOf X.N X.B w.2)
    good (fieldE X x) ∧ good (fieldE X x') ∧ (∀ i, IsCadlag (fieldS X x i)) ∧
      (∀ i, IsCadlag (fieldS X x' i)) ∧
      SameOutside a b x₀ W (fieldE X x) (fieldE X x') (fieldS X x) (fieldS X x') := by
  have h := (Bridge.noise_law X).toStickyNoise
  have hm : Measurable fun ω => (eClocks X ω,sNoise X ω) := h.clocks.1.prodMk h.measurable
  have h1 : StickyNoise (X.law.prod X.law) (fun w => eClocks X w.1) (fun w => sNoise X w.1) :=
    (sticky_through measurePreserving_fst h.clocks.1 h.measurable h.clocks.2.1 h.cadlag).2 h
  have h2 : StickyNoise (X.law.prod X.law) (fun w => eClocks X w.2) (fun w => sNoise X w.2) :=
    (sticky_through measurePreserving_snd h.clocks.1 h.measurable h.clocks.2.1 h.cadlag).2 h
  have paths := field_paths X.clocks
  filter_upwards [swap_good h1 h2 (indepFun_prod hm hm) hab x₀ W,
    Measure.quasiMeasurePreserving_fst.ae paths, Measure.quasiMeasurePreserving_snd.ae paths]
    with w hw p1 p2
  dsimp only
  rw [fieldE_redraw X hab p1, fieldS_redraw X hab p1 p2]
  exact hw

/-- **The redraw gives a `BoxPair`** at every lower age and with every bound, when the routes from
the box pass the test in both inputs and the old best rewards at the lower age are flat. -/
theorem redraw_pair (hab : a ≤ b) (x₀ : ℤ) (W : ℝ) : ∀ᵐ w ∂(X.law.prod X.law),
    let x := clocksOf X.N X.B w.1
    let x' := boxRedraw X (slabSites x₀ W) a b x (clocksOf X.N X.B w.2)
    let calm := fun (z : ClockField) (A : Time) (K : ℝ) => ∀ y₀ : ℤ, |(y₀:ℝ) - x₀| ≤ W →
      ∀ t ∈ Icc A b, ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ),
        NoiseRoute X.d (fieldE X z) (fieldS X z) A e t y₀ c y q → |(y:ℝ) - y₀| ≤ K ∧ |q| ≤ K
    ∀ (A : Time) (K G : ℝ), A ≤ a → 0 ≤ K → calm x A K → calm x' A K →
      (∀ y z : ℤ, |(y:ℝ) - x₀| ≤ W + K → |(z:ℝ) - x₀| ≤ W + K →
        layerBest X.d (fieldE X x) (fieldS X x) true A y ≤
          layerBest X.d (fieldE X x) (fieldS X x) true A z + G) →
      BoxPair X.d (fieldE X x) (fieldE X x') (fieldS X x) (fieldS X x') A a b x₀ W K G := by
  filter_upwards [redraw_same X hab x₀ W] with w hw x x' calm A K G hA hK old new range
  exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hA,hK,hw.2.2.2.2,old,new,range⟩

end TetrominoDeposition.Mix
