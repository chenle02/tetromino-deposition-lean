/-
Le Chen. C5 for T:line-variance (c), the probability conclusion of L:jar-time. Book, Chapter
13.
-/
module

public import TetrominoDeposition.Graphical.Marked

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.EveryJar

open Graphical

/-- In backward order, record the anchor and arrival index of each covering
launch together with the chosen input offset. Even a stay consumes a launch.
The horizon t for reading arrival indices stays fixed as the window shrinks. -/
def jarPath (n : Counts) (b : Marks) (t : Time) : ℤ → Set Time → List (Key × ℤ) → Prop
  | x, w, [] => ∀ p, ¬visible n b t x w p
  | x, w, (p, c) :: rest =>
      latest n b t x w p ∧ c ∈ readers (b p) ∧
        jarPath n b t (p.1 + c) (Ioo 0 (stamp n t p)) rest

/-- In the tail after a decision, the next cover is on its chosen input.
If there is no such cover the gap extends to time zero. -/
def jarHeadTime (n : Counts) (t : Time) : List (Key × ℤ) → Time
  | [] => 0
  | (p, _) :: _ => stamp n t p

/-- Physical time assigned to frequent marks. The initial wait from t to
the latest cover has no letter and contributes nothing. -/
def frequentTime (μ : Measure Mark) (n : Counts) (b : Marks) (t : Time) :
    List (Key × ℤ) → ℝ
  | [] => 0
  | (p, _) :: rest =>
      (if 1 / 8192 ≤ μ.real {b p} then (stamp n t p : ℝ) - jarHeadTime n t rest else 0) +
        frequentTime μ n b t rest

/-- Erasing launch keys gives precisely the offset lists of completed
graphical routes, with at most six inputs available at any cover. -/
def JarPathCodes : Prop :=
  (∀ g : Mark, (readers g).card ≤ 6) ∧
  ∀ n : Counts, regular n → ∀ (b : Marks) (t : Time) (y : ℤ) (cs : List ℤ),
    (∃ x z, Route n b 0 y (Ioc 0 t) cs x z) ↔
      ∃ l, jarPath n b t y (Ioc 0 t) l ∧ l.map Prod.snd = cs

/-- One bad path suffices, regardless of its reward or the tie order. -/
def shortFrequentTime {Ω : Type*} (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks)
    (t : Time) (y : ℤ) : Set Ω :=
  {ω | ∃ l, jarPath (N ω) (B ω) t y (Ioc 0 t) l ∧
    frequentTime μ (N ω) (B ω) t l < (t : ℝ) / 384}

/-- C5, L:jar-time with an absolute prefactor. Fix the terminal and time
before taking the probability of the union over all backward paths. -/
def JarTimeBound.{u} : Prop :=
  JarPathCodes ∧
  ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    ∀ (t : Time) (y : ℤ),
      MeasurableSet (shortFrequentTime μ N B t y) ∧
      P.real (shortFrequentTime μ N B t y) ≤ C * Real.exp (-(t : ℝ) / 4)

end TetrominoDeposition.EveryJar
