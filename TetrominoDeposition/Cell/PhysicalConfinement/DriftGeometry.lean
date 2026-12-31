/-
Le Chen. Common radius and flat comparison for translated strips. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.DriftTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

variable {w t : Time} {n : Counts} {a : Marks} {x y q : ℤ}
  {cs : List ℤ} {ζ z z' b : ℝ}

lemma output_cut (hr : Route n a w y (Ioc w (w+t)) cs x q) :
    modCutPos n a w (w+t) cs x y q (w+t) false y := by
  have ha : Route n a (w+t) y (Ioc (w+t) (w+t)) [] y 0 :=
    Route.stop (fun _ hu => (not_lt_of_ge hu.2 hu.1).elim)
  exact ⟨[],cs,0,q,ha,hr,rfl,(add_zero _).symm⟩

lemma strip_start (hr : Route n a w y (Ioc w (w+t)) cs x q)
    (hs : inPhysicalStrip n a w t z b ζ cs x y q) :
    |(y:ℝ) - z| ≤ 4 * ζ * b^2 := by
  simpa [modBackAge] using hs (w+t) false y ⟨le_self_add,le_rfl⟩ (output_cut hr)

def stripRadius (ζ b : ℝ) := ⌈15*ζ*b^2⌉₊

lemma strip_radius (hw : 1 < ζ*b^2) :
    1 ≤ stripRadius ζ b ∧ (stripRadius ζ b : ℝ) ≤ 16*ζ*b^2 := by
  unfold stripRadius
  have h : 0 < 15*ζ*b^2 := by linarith
  exact ⟨Nat.ceil_pos.mpr h,by linarith only [Nat.ceil_lt_add_one h.le,hw]⟩

lemma strip_inside (hw : 1 < ζ*b^2)
    (hz : z' = z ∨ z' = z + (⌈9*ζ*b^2⌉ : ℤ)) (hy : |(y:ℝ) - z'| ≤ 4*ζ*b^2) :
    ⌊z⌋ - (stripRadius ζ b : ℤ) ≤ y ∧ y ≤ ⌊z⌋ + (stripRadius ζ b : ℤ) := by
  have hn : 15*ζ*b^2 ≤ (stripRadius ζ b : ℝ) := Nat.le_ceil _
  have hz' : z ≤ z' ∧ z' ≤ z + 9*ζ*b^2 + 1 := by
    rcases hz with rfl|rfl
    · exact ⟨le_rfl,by linarith only [hw]⟩
    · constructor
      · linarith only [hw,Int.le_ceil (9*ζ*b^2)]
      · linarith only [Int.ceil_lt_add_one (9*ζ*b^2)]
  have h₁ : (⌊z⌋:ℝ) - (stripRadius ζ b : ℝ) ≤ y := by
    linarith only [(abs_le.mp hy).1,hz'.1,Int.floor_le z,hw,hn]
  have h₂ : (y:ℝ) ≤ (⌊z⌋:ℝ) + (stripRadius ζ b : ℝ) := by
    linarith only [(abs_le.mp hy).2,hz'.2,Int.lt_floor_add_one z,hw,hn]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

lemma weight_le_slab {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits} {ω : Ω}
    (hg : good (N ω)) (hr : Route (N ω) (marks (M ω)) w y (Ioc w (w+t)) cs x q) :
    (q:ℝ) ≤ slabFlat N M w t ω y := by
  have hu : 0 * (x:ℝ) + (q:ℝ) ≤
      flow realStep (N ω) (marks (M ω)) w (fun i => 0*(i:ℝ)) (w+t) y :=
    (profile_max hg (fun i => 0*(i:ℝ))).2 ⟨(cs,x,q),hr,rfl⟩
  change (q:ℝ) ≤ lineScore (N ω) (marks (M ω)) y (moveWindow w (initialWindow t)) .output 0
  rw [lineScore,incoming_eq,
    (tilted_incoming hg (moveWindow w (initialWindow t)).property 0).csSup_eq]
  simpa only [moveWindow, initialWindow, add_zero, zero_mul, zero_add, sub_zero] using hu

end TetrominoDeposition.Cell.PhysicalConfinement
