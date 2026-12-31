/-
Le Chen. L:word-projection. Filtering one block of independent letters. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjectionTarget
public import TetrominoDeposition.Ring.WordAverage
public import TetrominoDeposition.Ring.StationaryStep
public import TetrominoDeposition.Ring.TrialBlocks

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open MeasureTheory ProbabilityTheory Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]

def supported (μ : Measure Mark) (w : List (Letter L)) : Prop :=
  ∀ a ∈ w, 0 < μ.real {a.2}

omit [NeZero L] [IsProbabilityMeasure μ] in
lemma supported_fit (ha : Admissible L μ) {w : List (Letter L)} (hw : supported μ w) :
    Fits w := by
  intro a h
  apply ha.2
  intro e
  exact (hw a h).ne' (by rw [measureReal_def,e,ENNReal.toReal_zero])

lemma avg_le {F G : List (Letter L) → ℝ} (n : ℕ)
    (h : ∀ w, supported μ w → F w ≤ G w) :
    avg L μ n F ≤ avg L μ n G := by
  apply integral_mono_ae Integrable.of_finite Integrable.of_finite
  apply ae_iff_of_countable.mpr
  intro u hu
  apply h
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rw [wordLaw,Measure.pi_singleton] at hu
  by_contra! he
  have hz : (letterLaw L μ).real {u i} = 0 := by
    rw [letter_mass, le_antisymm he measureReal_nonneg,zero_div]
  exact hu (Finset.prod_eq_zero (Finset.mem_univ i)
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz))

lemma avg_eq {F G : List (Letter L) → ℝ} (n : ℕ)
    (h : ∀ w, supported μ w → F w = G w) :
    avg L μ n F = avg L μ n G :=
  le_antisymm (avg_le n fun w hw => (h w hw).le) (avg_le n fun w hw => (h w hw).ge)

lemma avg_sum {ι : Type} [Fintype ι] (n : ℕ) (F : ι → List (Letter L) → ℝ) :
    avg L μ n (fun w => ∑ i, F i w) = ∑ i, avg L μ n (F i) := by
  unfold avg
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite]

lemma avg_diff (n : ℕ) (F G : List (Letter L) → ℝ) :
    avg L μ n (fun w => F w - G w) = avg L μ n F - avg L μ n G :=
  integral_sub Integrable.of_finite Integrable.of_finite

lemma avg_head (n : ℕ) (F : List (Letter L) → ℝ) :
    avg L μ (n+1) F =
      ∫ a, avg L μ n (fun w => F (a::w)) ∂letterLaw L μ := by
  rw [Nat.add_comm,avg_add (stream_iid L μ) 1 n,avg_one (stream_iid L μ)]
  rfl

def atom (μ : Measure Mark) (w : List (Letter L)) : ℝ :=
  (1/(L:ℝ))^w.length * (w.map fun a => μ.real {a.2}).prod

def ticket (μ : Measure Mark) (n : ℕ) (w : List (Letter L)) : ℝ :=
  (Nat.choose (n+w.length) w.length : ℝ) * atom μ w

def matchList (r : Letter L → Bool) (u : List (Letter L))
    (F : List (Letter L) → ℝ) (w : List (Letter L)) : ℝ :=
  if w.filter r = u then F (w.filter (fun a => !(r a))) else 0

def vacant (r : Letter L → Bool) (F : List (Letter L) → ℝ)
    (w : List (Letter L)) : ℝ :=
  if w.filter r = [] then F w else 0

omit [NeZero L] in
lemma match_nil (r : Letter L → Bool) (F : List (Letter L) → ℝ) :
    matchList r [] F = vacant r F := by
  funext w
  unfold matchList vacant
  by_cases e : w.filter r = []
  · have hw : w.filter (fun a => !(r a)) = w := by
      apply List.filter_eq_self.mpr
      intro a ha
      cases ht : r a with
      | false => rfl
      | true =>
        have : a ∈ w.filter r := List.mem_filter.mpr ⟨ha,ht⟩
        simp [e] at this
    rw [hw]
  · simp [e]

omit [IsProbabilityMeasure μ] in
lemma match_short (r : Letter L → Bool) (u : List (Letter L))
    (F : List (Letter L) → ℝ) (n : ℕ) (hn : n < u.length) :
    avg L μ n (matchList r u F) = 0 := by
  have e (v : Fin n → Letter L) : matchList r u F (List.ofFn v) = 0 := by
    apply ite_eq_right
    intro h
    have := List.length_filter_le r (List.ofFn v)
    rw [h,List.length_ofFn] at this
    omega
  unfold avg
  simp only [e,integral_zero]

end TetrominoDeposition.FiniteRing.Test
