/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ClockFilm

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

lemma timed_sample {f : Time → ℕ} (hc : IsCadlag f) {g : Time → Time}
    (hg : Monotone g) (ht : Continuous g) : IsRightContinuous (f ∘ g) := by
  intro x
  apply (continuousWithinAt_Ioi_iff_Ici).mpr
  exact (continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous (g x))).comp
    ht.continuousWithinAt (fun _ hy => hg hy)

def early (t : Time) (f : Film) : Film := by
  refine ⟨atCut t (tape f),?_,?_⟩
  · intro i
    obtain ⟨hz,hm,hc⟩ := f.property.1 i
    have hg : Monotone (fun u : Time => min u t) := fun _ _ h => min_le_min_right _ h
    refine ⟨?_,hm.comp hg,timed_sample hc hg (by fun_prop),fun u =>
      ⟨_,(hm.comp hg).tendsto_leftLim u⟩⟩
    simpa [atCut,tape,stopped] using hz
  intro p
  simp only [atCut,tape,stopped]
  by_cases h : p.2 < f.val.1 p.1 t
  · rw [ite_eq_left h]
    exact f.property.2 p
  rw [ite_eq_right h]
  rfl

def late (t : Time) (f : Film) : Film := by
  refine ⟨resumeAt t (tape f),?_,fun p => f.property.2 _⟩
  intro i
  obtain ⟨_,hm,hc⟩ := f.property.1 i
  have hg : Monotone (fun u : Time => t+u) := fun _ _ h => add_le_add_right h t
  have h : Monotone (fun u => f.val.1 i (t+u) - f.val.1 i t) :=
    fun _ _ he => Nat.sub_le_sub_right (hm (hg he)) _
  exact ⟨by simp [resumeAt,tape],h,
    (timed_sample hc hg (by fun_prop)).continuous_comp
      (continuous_of_discreteTopology (f:=fun k => k - f.val.1 i t)),
    fun u => ⟨_,h.tendsto_leftLim u⟩⟩

def roll (k : ℤ) (f : Film) : Film :=
  ⟨(shift (-k) f.val.1,shiftMarks (-k) f.val.2),
    fun i => f.property.1 (i+ -k),fun p => f.property.2 (p.1+ -k,p.2)⟩

end Chord

end TetrominoDeposition.Cell
