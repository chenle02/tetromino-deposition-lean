/-
Le Chen. A visit at an arbitrary time is charged at the next integer time. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalWinners
public import TetrominoDeposition.Endgame.LocalBoundary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*}
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}
  {w : Ω × Profile ℝ}

lemma round_up {u : Time} (hu : u ≤ 2*(t:Time)) :
    ∃ k : ℕ, k ≤ 2*t ∧ u ≤ (k:Time) ∧ (k:ℝ) ≤ (u:ℝ)+1 := by
  refine ⟨⌈(u:ℝ)⌉₊,Nat.ceil_le.mpr ?_,?_,(Nat.ceil_lt_add_one u.2).le⟩
  · rw [← NNReal.coe_le_coe] at hu
    exact_mod_cast hu
  · rw [← NNReal.coe_le_coe,NNReal.coe_natCast]
    exact Nat.le_ceil (u:ℝ)

lemma visit_charge {cs : List ℤ} {i j x l f : ℤ} {u : Time}
    (hn : good (D.N w.1)) (hs : s ≤ 2 * (t:Time)) (hu : u ≤ s)
    (hp : Route (D.N w.1) (marks (D.A w.1)) 0 x (Ioc 0 u) cs i f)
    (he : w.2 i + (j:ℝ) = height (D.N w.1) (D.A w.1) s y w.2) (hj : j = f+l) :
    ∃ k : ℕ, k ≤ 2*t ∧ D.gain s y w ≤ D.gain k x w + |D.v| +
      ((l:ℝ) - ((s:ℝ)-u)*D.v + (w.2 x - w.2 y)) := by
  obtain ⟨k,hk,huk,hku⟩ := round_up (hu.trans hs)
  refine ⟨k,hk,?_⟩
  have hh := ((full_max hn (D.A w.1) u x w.2).2 ⟨(cs,i,f),hp,rfl⟩).trans
    (height_mono hn huk)
  have hd : ((k:ℝ)-(u:ℝ)) * D.v ≤ |D.v| := by
    have h₀ : (u:ℝ) ≤ k := by simpa only [← NNReal.coe_le_coe,NNReal.coe_natCast] using huk
    exact (mul_le_mul_of_nonneg_left (le_abs_self D.v) (by linarith)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  unfold LocalData.gain
  rw [← he,hj,Int.cast_add,NNReal.coe_natCast]
  change w.2 i + (f:ℝ) ≤ _ at hh
  linarith only [hh,hd]

def reachBand (A v : ℝ) := 3*band A + 4*A*|v| + 1

lemma reachBand_one (hA : 1 ≤ A) (v : ℝ) : 1 ≤ reachBand A v := by
  unfold reachBand
  linarith only [band_one A,show 0 ≤ 4*A*|v| by positivity]

end TetrominoDeposition.Endgame
