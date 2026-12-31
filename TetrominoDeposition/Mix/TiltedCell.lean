/-
Le Chen. Towards L:mix-tilt: the paths of one block that start in one
cell are read from its record, and two bounds on the probability of a high value give the
exponential moment. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedMoment
public import TetrominoDeposition.Mix.PathReader
import TetrominoDeposition.Mix.TiltedTail
import TetrominoDeposition.Shells.Tilted.TwoLevel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.TiltedMean

open Ages (Diagram)
open Graphical Cell
open PathMotion (runs gain Value Over over_meas path_of_over over_of_path)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- Some path of the ages from e to e + t from the cell of z has a value above h, in units of b. -/
def high (w l c b e t z h : ℝ) : Set S :=
  {ω | ∃ (cs : List ℤ) (x y q : ℤ), runs X ω e (e + t) cs x y q ∧ |(y:ℝ) - z| ≤ c / 2 ∧
    h < (value X w t x y q + l * |(x:ℝ) - y|) / b}

/-- The value of a whole path for the reader. The two cuts are at zero. -/
def wholeValue (w l b t h : ℝ) : Value := fun _ c₂ _ p y q =>
  if c₂ = 0 then (value X w t p y q + l * |(p:ℝ) - y|) / b else h

/-- The set of records of `high`. -/
def highRecord (w l c b t z h : ℝ) : Set (Counts × Marks) :=
  Over {0} (X.physical t) z (c / 2) (wholeValue X w l b t h) h

lemma empty_run {n : Counts} {m : Marks} {a : Time} {x y q : ℤ} {cs : List ℤ}
    (h : Route n m a y (Ioc a a) cs x q) : x = y ∧ q = 0 := by
  rw [Ioc_self] at h
  cases h with
  | stop _ => exact ⟨rfl, rfl⟩
  | step hu => exact absurd (by assumption) (notMem_empty _)

lemma high_iff {w l c b e t z h : ℝ} (hb : 0 < b) (he : 0 ≤ e) (ht : 0 ≤ t) {ω : S}
    (hn : good (X.N ω)) :
    slabRecord X e t ω ∈ highRecord X w l c b t z h ↔ ω ∈ high X w l c b e t z h := by
  unfold slabRecord highRecord
  rw [X.physical_add he ht]
  constructor
  · intro hr
    obtain ⟨c₁, c₂, h₁₂, -, x, p', p, y, q₁, q₂, q₃, l₁, l₂, l₃, hy, hF, r₁, r₂, r₃⟩ :=
      path_of_over hn hr
    unfold wholeValue at hF
    split_ifs at hF with h₀
    · subst h₀
      obtain rfl : c₁ = 0 := le_antisymm h₁₂ bot_le
      rw [add_zero] at r₁ r₂ r₃
      obtain ⟨-, rfl⟩ := empty_run r₁
      obtain ⟨-, rfl⟩ := empty_run r₂
      rw [zero_add, zero_add] at hF
      refine ⟨l₃, p, y, q₃, ?_, hy, hF⟩
      unfold runs
      rwa [X.physical_add he ht]
    · exact absurd hF (lt_irrefl _)
  · rintro ⟨cs, x, y, q, hq, hy, hF⟩
    unfold runs at hq
    rw [X.physical_add he ht] at hq
    have hnil : Route (X.N ω) (marks (X.B ω)) (X.physical e) x
        (Ioc (X.physical e) (X.physical e + 0)) [] x 0 := by
      rw [add_zero, Ioc_self]
      exact .stop fun u hu => absurd hu (notMem_empty u)
    refine over_of_path hn (c₁ := 0) (c₂ := 0) (x := x) (p' := x) (p := x) (y := y) (a₁ := 0)
      (a₂ := 0) (a₃ := q) (l₁ := []) (l₂ := []) (l₃ := cs) ?_ rfl rfl le_rfl bot_le hy ?_ hnil ?_ ?_
    · intro p' p y i j hij
      have h₁ : X.d * (i:ℝ) ≤ X.d * j :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hij) X.d_pos.le
      simp only [wholeValue, value, gain, ↓reduceIte]
      gcongr
    · simpa only [wholeValue, ↓reduceIte, zero_add] using hF
    · simpa only [add_zero] using hnil
    · simpa only [add_zero] using hq

/-- **One block.** -/
theorem cell_bound {w l c b t H K b₀ δ C : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hH : 0 < H) (hC : 0 < C)
    (h₀ : ∀ e z : ℝ, 0 ≤ e → X.law.real (high X w l c b e t z b₀) ≤ δ)
    (h₁ : ∀ e z : ℝ, 0 ≤ e → ∀ n : ℕ, X.law.real (high X w l c b e t z (K + (n+1))) ≤
      C * Real.exp (-(2 * H * (n+1)))) :
    CellBound X w l c (H / b) t (ENNReal.ofReal (Real.exp (H * b₀) +
      Real.exp (H * (K+1)) * (δ + C * (1 - Real.exp (-H))⁻¹))) := by
  have := X.prob
  intro e z he
  have hR := slab_meas X e t
  have hE : ∀ h, MeasurableSet (highRecord X w l c b t z h) := fun h =>
    over_meas (countable_singleton 0) _ _ _ _ _
  have : IsProbabilityMeasure (X.law.map (slabRecord X e t)) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have hp : ∀ h, (X.law.map (slabRecord X e t)).real (highRecord X w l c b t z h) =
      X.law.real (high X w l c b e t z h) := fun h => by
    rw [map_measureReal_apply hR (hE h)]
    refine measureReal_congr ?_
    filter_upwards [TiltedVariance.ready X] with ω hω
    exact high_iff X hb he ht hω.1
  obtain ⟨hi, hm, hae⟩ := Shells.Tilted.two_level (μ := X.law.map (slabRecord X e t)) (hE b₀)
    (fun n : ℕ => hE (K + (n+1))) (K := K) (b₀ := b₀) hH hC ((hp _).trans_le (h₀ e z he))
    (fun n => (hp _).trans_le (h₁ e z he n))
  let L := Shells.Tilted.twoLevel H K b₀ (highRecord X w l c b t z b₀)
    fun n : ℕ => highRecord X w l c b t z (K + (n+1))
  have hL : Measurable L := Shells.Tilted.twoLevel_meas H K b₀ (hE b₀) fun n : ℕ => hE (K + (n+1))
  have hV : Measurable fun r => ENNReal.ofReal (Real.exp (H * L r)) :=
    (Real.measurable_exp.comp (hL.const_mul H)).ennreal_ofReal
  refine ⟨fun r => ENNReal.ofReal (Real.exp (H * L r)), hV,
    fun r => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ?_, ?_⟩
  · rw [← lintegral_map hV hR, ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hm
  · filter_upwards [ae_of_ae_map hR.aemeasurable hae, TiltedVariance.ready X] with ω hω hn cs x y q
      hq hy
    have h₂ := hω ((value X w t x y q + l * |(x:ℝ) - y|) / b)
      (fun h => (high_iff X hb he ht hn.1).2 ⟨cs, x, y, q, hq, hy, h⟩)
      (fun n h => (high_iff X hb he ht hn.1).2 ⟨cs, x, y, q, hq, hy, h⟩)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    calc _ = H * ((value X w t x y q + l * |(x:ℝ) - y|) / b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hH.le

end TetrominoDeposition.Mix.TiltedMean
