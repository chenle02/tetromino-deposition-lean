/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.AnyCoupling

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma outside_same (h : clipRecord 0 t (tape f) = clipRecord 0 t (tape g))
    (h' : clipRecord (t+s) l (tape f) = clipRecord (t+s) l (tape g)) :
    outsideSame t s l f g := by
  have he : excerpt 0 t f = excerpt 0 t g := Subtype.ext h
  rw [excerpt,late_zero,excerpt,late_zero] at he
  exact ⟨he,Subtype.ext h'⟩

lemma lift_coupling (hc : MarkedClocks α ρ frames flags) (ht : t+s+l = T)
    (h : WithinCost (ρ.prod ρ) (Y+Y) (refreshBound t s T w c))
    {U V : Ω → Catalogue} {J K : Ω → Film}
    (hj : MeasurePreserving J P ρ) (hk : MeasurePreserving K P ρ)
    (hj' : ∀ᵐ ω ∂P, tape (J ω) = U ω) (hk' : ∀ᵐ ω ∂P, tape (K ω) = V ω)
    (he : ∀ᵐ ω ∂P, clipRecord 0 t (U ω) = clipRecord 0 t (V ω) ∧
      clipRecord (t+s) l (U ω) = clipRecord (t+s) l (V ω)) :
    WithinCost P (8*Y) (fun ω => |recordScore T w (U ω)-recordScore T w (V ω)| ≤ 2*c) := by
  have hh : ∀ᵐ ω ∂P, outsideSame t s l (J ω) (K ω) := by
    filter_upwards [hj',hk',he] with ω h₁ h₂ h₃
    rw [← h₁,← h₂] at h₃
    exact outside_same h₃.1 h₃.2
  apply (arbitrary_coupling hc ht h hj hk hh).mp
  filter_upwards [hj',hk'] with ω h₁ h₂
  rw [← h₁,← h₂]
  exact id

end Chord

end TetrominoDeposition.Cell
