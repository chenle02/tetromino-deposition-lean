/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkExtension

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

/-- Duration remaining after i uses of fraction θ. -/
def linkTime (θ : ℝ) (t : Time) (i : ℕ) : Time :=
  (1-θ).toNNReal^i*t

lemma link_time_real (hθ : θ ≤ 1/13) (t : Time) (i : ℕ) :
    (linkTime θ t i:ℝ) = (1-θ)^i*t := by
  simp [linkTime,Real.coe_toNNReal _ (show 0 ≤ 1-θ by linarith)]

@[simp] lemma link_time_start (θ : ℝ) (t : Time) : linkTime θ t 0 = t := by
  simp [linkTime]

lemma link_time_step (hθ : θ ≤ 1/13) (t : Time) (i : ℕ) :
    (linkTime θ t (i+1):ℝ) = (1-θ)*(linkTime θ t i:ℝ) := by
  rw [link_time_real hθ,link_time_real hθ,pow_succ]
  ring

lemma link_time_bound (hθ : 0 < θ) (hu : θ ≤ 1/13) (t : Time) (i : ℕ) :
    (linkTime θ t i:ℝ) ≤ (t:ℝ) := by
  rw [link_time_real hu]
  exact mul_le_of_le_one_left t.2 (pow_le_one₀ (by linarith) (by linarith))

lemma link_tick (hc : MarkedClocks α P N M) (ha : 0 < (α:ℝ))
    (hf : LinkTail P N M V (θ*h) B D) (hD : 0 ≤ D)
    (hV : 1 < V) (hg : 0 < g) (hv : velocity P N (marks ∘ M) 0 ≤ g*(V-1))
    (hb : b+g ≤ (α:ℝ)) (hθb : 4*θ ≤ b)
    (hh : 0 < h) (hh' : 2*h ≤ (l:ℝ))
    (hθ : 0 < θ) (hθ' : θ ≤ 1/13) (hr : 0 < r) (hr' : r ≤ 1) (hk : 12*θ*l*r ≤ h)
    (hu : (u:ℝ) = (1-θ)*l)
    (h₁ : 1 ≤ θ*l) (h₂ : (l:ℝ) ≤ B) (h₃ : 12*θ*h/r ≤ ξ*u)
    (hE : 0 ≤ E) (x y : ℤ) (hx : |(x:ℝ)-y| ≤ b*l) :
    let v := velocity P N (marks ∘ M)
    (∀ z : ℤ, |(x:ℝ)-z| ≤ (b+ξ)*u → P.real (linkFailure N M v V u x z C) ≤ E) →
      P.real (linkFailure N M v V l x y (h+C)) ≤ 4*D+E := by
  have hl : 0 < (l:ℝ) := by linarith
  exact link_extend hc ha hf hD hV hg hv hb hθb hl hh hh' hθ hθ' hr hr' hk
    (d:=⟨θ*l,(mul_pos hθ hl).le⟩) rfl hu h₁
    ((mul_le_of_le_one_left hl.le (by linarith : θ ≤ 1)).trans h₂)
    (by linarith only [h₃]) hE x y hx

end Chord

end TetrominoDeposition.Cell
