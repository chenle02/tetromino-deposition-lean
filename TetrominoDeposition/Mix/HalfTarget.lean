/-
Le Chen. The step from good words to regular words in one window: statement only. Book,
Chapter 14 (L:power-log).
-/
module

public import TetrominoDeposition.Mix.PaySumTarget
public import TetrominoDeposition.Mix.GoodWindows

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

/-- **The found event in one window.** As `OldIn`, but the box has 2l to 4l-2 ordinary sites, and
its ordinary letters x satisfy two conditions of `GoodWindow` in place of the regular shape: at
most half of the words with ordinary part x are irregular, and x has at least Kh/2 letters. -/
def FoundIn (α : unitInterval) (h : Time) (d : ℤ) (H l : ℕ) (Λ r : ℝ) (y : ℤ) (u b g : ℝ)
    (U V R : List Launch) : Prop :=
  let W := U ++ V ++ R
  suffixHeight u W y - u*y + b - suffixHeight u W 0 ≤ g ∧
  ∃ (A : List Launch) (i m : ℤ) (K : ℕ), CrossesIn y u b U V R A i ∧
    BoxAt V l (crossSite y u b (U ++ A) i) m (m+K) ∧
    d ≤ m+1 ∧ m+K+1 < d+H ∧ 2*l ≤ K ∧ K+2 ≤ 4*l ∧
    badShare α h Λ r K (dropVacancy K (boxPart m K V)) ≤ 1/2 ∧
    (K:ℝ)*h/2 ≤ (dropVacancy K (boxPart m K V)).length

/-- Claims 2 and 3 of Step 6: the found event costs at most twice the old event of `WindowPay`,
with 1/(12α) complete layers. -/
def HalfShare : Prop :=
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    ∀ (d : ℤ) (H : ℕ) [NeZero H] (s t T : Time), s ≤ t → t ≤ T →
    ∀ (l : ℕ) (Λ r g : ℝ), 2 ≤ l → 1 ≤ Λ → 1 ≤ r → 1/2 ≤ (α:ℝ)*(t-s : Time) →
      156*Λ*((α:ℝ)*l*r) ≤ 1 → ∀ (y : ℤ) (u b : ℝ), 1 ≤ y → 0 ≤ u →
        let X := fun s t ω => sliceWord d H (N ω) (B ω) s t
        P.real {ω | FoundIn α (t-s) d H l Λ r y u b g (X t T ω) (X s t ω) (X 0 s ω)} ≤
          2*P.real {ω | OldIn d H l Λ r (1/(12*(α:ℝ))) y u b g (X t T ω) (X s t ω) (X 0 s ω)}

end TetrominoDeposition.Mix
